"""
For every valid linear inference P -> Q on n <= N variables (unit-free, negation-free,
same variables, P up to isomorphism), test {s,m}-derivability; for the underivable
ones test single-zigzag derivability (identity/cut anywhere, unit-free).
"""
import sys, time
from functools import lru_cache
from collections import deque
from webs import ms_steps, tt, nontrivial, cotree
from layered import layered

def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]

def make_gen(n):
    @lru_cache(None)
    def gen(S, kind):  # kind: 'all', 'and', 'or'  (top connective of non-leaf)
        verts = [i for i in range(n) if S >> i & 1]
        out = []
        if len(verts) == 1:
            return (tuple(0 for _ in range(n)),) if kind == "all" or True else ()
        for top in ("or", "and"):
            if kind not in ("all", top):
                continue
            for part in set_partitions(verts):
                if len(part) < 2:
                    continue
                blocks = [sum(1 << v for v in b) for b in part]
                child_kind = "and" if top == "or" else "or"
                opts = []
                for B in blocks:
                    if B & (B - 1) == 0:
                        opts.append(gen(B, "all"))
                    else:
                        opts.append(gen(B, child_kind))
                combos = [tuple(0 for _ in range(n))]
                for bi, (B, ob) in enumerate(zip(blocks, opts)):
                    new = []
                    for c in combos:
                        for g in ob:
                            new.append(tuple(c[i] | g[i] for i in range(n)))
                    combos = new
                for c in combos:
                    adj = list(c)
                    if top == "and":
                        for B in blocks:
                            for v in range(n):
                                if B >> v & 1:
                                    adj[v] |= S & ~B
                    out.append(tuple(adj))
        return tuple(out)
    return gen

def canon(adj):
    def rec(node):
        typ, mask, ch = node
        if typ == "var":
            return "v"
        return typ[0] + "(" + ",".join(sorted(rec(c) for c in ch)) + ")"
    return rec(cotree(adj))

def reach(P):
    seen = {P}
    dq = deque([P])
    while dq:
        g = dq.popleft()
        for _, h, _ in ms_steps(g):
            if h not in seen:
                seen.add(h)
                dq.append(h)
    return seen

def run(n):
    gen = make_gen(n)
    allg = gen((1 << n) - 1, "all")
    assert len(set(allg)) == len(allg)
    reps = {}
    for g in allg:
        reps.setdefault(canon(g), g)
    tts = {g: tt(g) for g in allg}
    stats = dict(graphs=len(allg), classes=len(reps), valid=0, derivable=0,
                 underivable=0, underivable_nontrivial=0, zigzag=0)
    hits = []
    t0 = time.time()
    for c, P in reps.items():
        tP = tts[P]
        valid = [Q for Q in allg if Q != P and tP & ~tts[Q] == 0]
        R = reach(P)
        stats["valid"] += len(valid)
        for Q in valid:
            if Q in R:
                stats["derivable"] += 1
                continue
            stats["underivable"] += 1
            if nontrivial(P, Q):
                stats["underivable_nontrivial"] += 1
            for k in range(n):
                found, info = layered(P, Q, k)
                if found:
                    stats["zigzag"] += 1
                    hits.append((P, Q, k))
                    break
    stats["secs"] = round(time.time() - t0, 1)
    return stats, hits

if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        stats, hits = run(n)
        print(n, stats, flush=True)
        for P, Q, k in hits[:5]:
            from webs import to_str
            names = "abcdefgh"[:n]
            print("   HIT:", to_str(P, names), "->", to_str(Q, names), "zigzag on", names[k], flush=True)
