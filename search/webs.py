"""
Linear (unit-free, negation-free) formulas as relation webs (cographs).
Vertices 0..n-1; adj[i] = bitmask of vertices whose lcc with i is AND.
Switch / medial as edge-flips on webs; BFS with semantic pruning.
"""
from itertools import combinations

# ---------- parsing ----------
def tokenize(s):
    s = s.replace("∧", "&").replace("∨", "|")
    toks, i = [], 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c in "()&|":
            toks.append(c); i += 1
        else:
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] in "'_"):
                j += 1
            toks.append(s[i:j]); i = j
    return toks

def parse(s):
    toks = tokenize(s); pos = [0]
    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None
    def eat(t=None):
        tok = toks[pos[0]]
        assert t is None or tok == t, (tok, t, s)
        pos[0] += 1
        return tok
    def expr():
        left = atom()
        op = peek()
        if op in ("&", "|"):
            parts = [left]
            while peek() == op:
                eat(op); parts.append(atom())
            return ("and" if op == "&" else "or", parts)
        return left
    def atom():
        if peek() == "(":
            eat("("); e = expr(); eat(")"); return e
        return ("var", eat())
    e = expr()
    assert pos[0] == len(toks)
    return e

def vars_of(t):
    if t[0] == "var":
        return [t[1]]
    out = []
    for c in t[1]:
        out += vars_of(c)
    return out

def web_of_tree(t, idx, n):
    adj = [0] * n
    def rec(t):
        if t[0] == "var":
            return 1 << idx[t[1]]
        ms = [rec(c) for c in t[1]]
        if t[0] == "and":
            for a, b in combinations(ms, 2):
                for i in range(n):
                    if a >> i & 1: adj[i] |= b
                    if b >> i & 1: adj[i] |= a
        return sum(ms)
    rec(t)
    return tuple(adj)

# ---------- cotree ----------
def components(mask, adj, complement=False):
    comps = []
    rest = mask
    while rest:
        v = rest & -rest
        comp = v
        frontier = v
        while frontier:
            u = (frontier & -frontier).bit_length() - 1
            frontier &= frontier - 1
            nb = adj[u] & mask
            if complement:
                nb = mask & ~nb & ~(1 << u)
            new = nb & ~comp
            comp |= new
            frontier |= new
        comps.append(comp)
        rest &= ~comp
    return comps

def cotree(adj, mask=None):
    n = len(adj)
    if mask is None:
        mask = (1 << n) - 1
    if mask & (mask - 1) == 0:
        return ("var", mask, [])
    cs = components(mask, adj)
    if len(cs) > 1:
        return ("or", mask, [cotree(adj, c) for c in cs])
    cs = components(mask, adj, complement=True)
    assert len(cs) > 1, "not a cograph"
    return ("and", mask, [cotree(adj, c) for c in cs])

def nodes(t):
    yield t
    for c in t[2]:
        yield from nodes(c)

def ordered_bipartitions(items):
    k = len(items)
    for m in range(1, (1 << k) - 1):
        A = 0; B = 0
        for i in range(k):
            if m >> i & 1: A |= items[i]
            else: B |= items[i]
        yield A, B

def nonempty_subsets(items):
    k = len(items)
    for m in range(1, 1 << k):
        S = 0
        for i in range(k):
            if m >> i & 1: S |= items[i]
        yield S

def set_edges(adj, X, Y, val):
    adj = list(adj)
    n = len(adj)
    for i in range(n):
        if X >> i & 1:
            adj[i] = (adj[i] | Y) if val else (adj[i] & ~Y)
        if Y >> i & 1:
            adj[i] = (adj[i] | X) if val else (adj[i] & ~X)
    return tuple(adj)

def ms_steps(adj):
    """Yield (rule, new_adj, info) for every switch/medial step (mod AC)."""
    t = cotree(adj)
    for X in nodes(t):
        typ, _, ch = X
        if typ == "and":
            for Y in ch:
                if Y[0] != "or":
                    continue
                others = [c[1] for c in ch if c is not Y]
                ych = [c[1] for c in Y[2]]
                for A in nonempty_subsets(others):
                    for B, C in ordered_bipartitions(ych):
                        yield "s", set_edges(adj, A, C, False), (A, B, C)
        elif typ == "or":
            ands = [c for c in ch if c[0] == "and"]
            for Y1, Y2 in combinations(ands, 2):
                for A, B in ordered_bipartitions([c[1] for c in Y1[2]]):
                    for C, D in ordered_bipartitions([c[1] for c in Y2[2]]):
                        a2 = set_edges(adj, A, D, True)
                        a2 = set_edges(a2, B, C, True)
                        yield "m", a2, (A, B, C, D)

# ---------- semantics ----------
_tt_cache = {}
def var_tts(n):
    if n not in _tt_cache:
        N = 1 << n
        res = []
        for i in range(n):
            bits = 0
            for a in range(N):
                if a >> i & 1:
                    bits |= 1 << a
            res.append(bits)
        _tt_cache[n] = res
    return _tt_cache[n]

def tt(adj):
    n = len(adj)
    vt = var_tts(n)
    def rec(node):
        typ, mask, ch = node
        if typ == "var":
            return vt[mask.bit_length() - 1]
        vals = [rec(c) for c in ch]
        r = vals[0]
        for v in vals[1:]:
            r = (r & v) if typ == "and" else (r | v)
        return r
    return rec(cotree(adj))

def implies(a, b):
    return tt(a) & ~tt(b) == 0

def nontrivial(a, b):
    n = len(a)
    ta, tb = tt(a), tt(b)
    vt = var_tts(n)
    full = (1 << (1 << n)) - 1
    for x in range(n):
        # trivial at x iff a[x:=1] -> b[x:=0] valid
        sel0 = full & ~vt[x]
        # a[x:=1](alpha) = a(alpha with x=1); compare on assignments with x=0
        a1 = (ta & vt[x]) >> (1 << x)    # values of a at x=1 placed at x=0 slots
        b0 = tb & sel0
        if (a1 & sel0) & ~b0 == 0:
            return False
    return True

def to_str(adj, names):
    def rec(node):
        typ, mask, ch = node
        if typ == "var":
            return names[mask.bit_length() - 1]
        op = " ∧ " if typ == "and" else " ∨ "
        return "(" + op.join(rec(c) for c in ch) + ")"
    s = rec(cotree(adj))
    return s[1:-1] if s.startswith("(") else s

# ---------- search ----------
def reachable(src, dst, limit=5_000_000):
    """BFS for src ->{s,m}* dst, pruning states not implying dst.
    Returns (found, path or None, visited_count)."""
    if src == dst:
        return True, [src], 1
    tdst = tt(dst)
    parent = {src: None}
    frontier = [src]
    while frontier:
        nxt = []
        for g in frontier:
            for rule, h, info in ms_steps(g):
                if h in parent:
                    continue
                if tt(h) & ~tdst:
                    continue
                parent[h] = (g, rule)
                if h == dst:
                    path = [h]
                    while parent[path[-1]] is not None:
                        path.append(parent[path[-1]][0])
                    return True, path[::-1], len(parent)
                nxt.append(h)
                if len(parent) > limit:
                    return None, None, len(parent)
        frontier = nxt
    return False, None, len(parent)
