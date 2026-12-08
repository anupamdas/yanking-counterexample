"""
Exhaustive search for unit-free single-zigzag derivations P -> Q, with the
identity and the cut allowed at ANY point of the derivation.

Vertices of P, Q: 0..n-1.  Fix the zigzag atom k (an atom of P).
  layer 0 : webs on V                (before the identity)
  layer 1 : webs on V + {n, n+1}     (after ai↓; n = a°, n+1 = ā)
  layer 2 : webs on V                (after ai↑ on k ∧ ā; a° renamed to k)
Rules: s, m (mod AC) in every layer;
       ai↓ :  C  ->  C ∧ (a° ∨ ā)       for any module C        (layer 0 -> 1)
       ai↑ :  D ∨ (k ∧ ā)  ->  D        (k ∧ ā a disjunct)      (layer 1 -> 2)
Pruning (sound): reading a° := k and ā := ¬k, every line F satisfies P => F => Q.
"""
from collections import defaultdict, deque
from webs import cotree, nodes, ms_steps, var_tts, tt
from zigzag import modules, build_M


def tt_leaves(adj, leaf):
    def rec(node):
        typ, mask, ch = node
        if typ == "var":
            return leaf[mask.bit_length() - 1]
        vals = [rec(c) for c in ch]
        r = vals[0]
        if typ == "and":
            for v in vals[1:]:
                r &= v
        else:
            for v in vals[1:]:
                r |= v
        return r
    return rec(cotree(adj))


def try_cut(adj, k):
    """If (k ∧ ā) is a disjunct, remove it and rename a° -> k. Else None."""
    n2 = len(adj)
    n = n2 - 2
    abar, acirc = n + 1, n
    target = (1 << k) | (1 << abar)
    t = cotree(adj)
    found = [False]

    def rec(node, parent):
        typ, mask, ch = node
        if mask == target:
            if typ == "and" and parent is not None and parent[0] == "or":
                found[0] = True
            return
        for c in ch:
            if c[1] & target == target:
                rec(c, node)
    rec(t, None)
    if not found[0]:
        return None
    perm = {i: i for i in range(n) if i != k}
    perm[acirc] = k
    new = [0] * n
    for old, ni in perm.items():
        b = 0
        for j, nj in perm.items():
            if adj[old] >> j & 1:
                b |= 1 << nj
        new[ni] = b
    return tuple(new)


def layered(P, Q, k, limit=3_000_000):
    """Forward search graph with pruning. Returns (found, info) where info has
    the useful identity placements, cut placements, a shortest path, and sizes."""
    n = len(P)
    vt = var_tts(n)
    full = (1 << (1 << n)) - 1
    tP, tQ = tt(P), tt(Q)
    leaf1 = list(vt) + [vt[k], full & ~vt[k]]

    def ok(state):
        layer, g = state
        t = tt_leaves(g, leaf1 if layer == 1 else vt)
        return (tP & ~t) == 0 and (t & ~tQ) == 0

    start = (0, P)
    target = (2, Q)
    seen = {start}
    bad = set()
    edges = defaultdict(list)
    frontier = [start]
    while frontier:
        nxt = []
        for node in frontier:
            layer, g = node
            succs = [((layer, h), r) for r, h, _ in ms_steps(g)]
            if layer == 0:
                for C in modules(g):
                    succs.append(((1, build_M(g, C)), ("ai↓", C)))
            elif layer == 1:
                h = try_cut(g, k)
                if h is not None:
                    succs.append(((2, h), "ai↑"))
            for s, lab in succs:
                if s in bad:
                    continue
                if s not in seen:
                    if not ok(s):
                        bad.add(s)
                        continue
                    seen.add(s)
                    nxt.append(s)
                edges[node].append((s, lab))
        frontier = nxt
        if len(seen) > limit:
            return None, {"size": len(seen)}
    sizes = {L: sum(1 for s in seen if s[0] == L) for L in (0, 1, 2)}
    if target not in seen:
        return False, {"sizes": sizes}
    # backward usefulness
    rev = defaultdict(list)
    for u, lst in edges.items():
        for v, lab in lst:
            rev[v].append(u)
    useful = {target}
    dq = deque([target])
    while dq:
        v = dq.popleft()
        for u in rev[v]:
            if u not in useful:
                useful.add(u)
                dq.append(u)
    idents = {v for u, lst in edges.items() if u in useful
              for v, lab in lst if v in useful and u[0] == 0 and v[0] == 1}
    cuts = {u for u, lst in edges.items() if u in useful
            for v, lab in lst if v in useful and u[0] == 1 and v[0] == 2}
    # shortest path
    par = {start: None}
    dq = deque([start])
    while dq:
        u = dq.popleft()
        if u == target:
            break
        for v, lab in edges[u]:
            if v in useful and v not in par:
                par[v] = (u, lab)
                dq.append(v)
    path = []
    cur = target
    while cur is not None:
        p = par[cur]
        path.append((cur, p[1] if p else None))
        cur = p[0] if p else None
    path.reverse()
    return True, {"sizes": sizes, "useful": len(useful),
                  "identity_placements": idents, "cut_placements": cuts,
                  "path": path}
