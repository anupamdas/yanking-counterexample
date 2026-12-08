"""
Single identity–cut zigzag search.
Premise P, conclusion Q on vertices 0..n-1, cut atom z = k.
Middle formulas have two extra vertices: zp = n (the identity's positive atom,
which becomes z in the conclusion) and w = n+1 (the identity's negative atom).
  M = P with (zp ∨ w) conjoined to a subformula C of P          (after ai↓)
  N = Q[z:=zp] with (z ∧ w) disjoined to a subformula D          (before ai↑)
P ->ai↓ M ->{s,m}* N ->ai↑ Q is then a derivation whose flow is one zigzag.
"""
from webs import *

def modules(adj):
    t = cotree(adj)
    out = set()
    for X in nodes(t):
        out.add(X[1])
        ch = [c[1] for c in X[2]]
        k = len(ch)
        if k >= 3:
            for m in range(1, (1 << k) - 1):
                if bin(m).count("1") >= 2:
                    S = 0
                    for i in range(k):
                        if m >> i & 1:
                            S |= ch[i]
                    out.add(S)
    return sorted(out)

def outside_nbrs(adj, S):
    i = (S & -S).bit_length() - 1
    return adj[i] & ~S

def build_M(P, C):
    n = len(P)
    zp, w = n, n + 1
    nb = C | outside_nbrs(P, C)
    adj = [a for a in P] + [0, 0]
    for i in range(n):
        if nb >> i & 1:
            adj[i] |= (1 << zp) | (1 << w)
    adj[zp] = nb
    adj[w] = nb
    return tuple(adj)

def relabel(adj, perm):
    """perm: old index -> new index; returns adj on max(new)+1 vertices"""
    m = max(perm.values()) + 1
    new = [0] * m
    for old, a in enumerate(adj):
        if old not in perm:
            continue
        b = 0
        for j in range(len(adj)):
            if a >> j & 1:
                b |= 1 << perm[j]
        new[perm[old]] = b
    return new

def build_N(Q, k, D):
    """Q on 0..n-1; z=k renamed to zp=n; cut pair (k, w=n+1) disjoined to module D of Q'."""
    n = len(Q)
    zp, w = n, n + 1
    perm = {i: i for i in range(n)}
    perm[k] = zp
    Qp = relabel(Q, perm)          # on vertices 0..n, vertex k now isolated/unused
    Qp += [0] * (n + 2 - len(Qp))
    Qp[k] = 0
    nb = outside_nbrs_list(Qp, D)  # D is a module of Q' (subset of V\{k} ∪ {zp})
    for i in range(n + 2):
        if nb >> i & 1:
            Qp[i] |= (1 << k) | (1 << w)
    Qp[k] = nb | (1 << w)
    Qp[w] = nb | (1 << k)
    return tuple(Qp)

def outside_nbrs_list(adj, S):
    i = (S & -S).bit_length() - 1
    return adj[i] & ~S

def qprime_modules(Q, k):
    n = len(Q)
    perm = {i: i for i in range(n)}
    perm[k] = n
    Qp = relabel(Q, perm)
    # Qp lives on vertices (0..n-1 minus k) ∪ {n}; compute modules on the compacted graph
    verts = [i for i in range(n + 1) if i != k]
    pos = {v: j for j, v in enumerate(verts)}
    comp = [0] * n
    for v in verts:
        b = 0
        for u in verts:
            if Qp[v] >> u & 1:
                b |= 1 << pos[u]
        comp[pos[v]] = b
    mods = []
    for S in modules(tuple(comp)):
        T = 0
        for j in range(n):
            if S >> j & 1:
                T |= 1 << verts[j]
        mods.append(T)
    return mods

def zigzag_search(P, Q, names, limit=2_000_000, verbose=True):
    n = len(P)
    results = []
    stats = dict(pairs=0, valid=0)
    for k in range(n):
        Ms = [(C, build_M(P, C)) for C in modules(P)]
        Ns = [(D, build_N(Q, k, D)) for D in qprime_modules(Q, k)]
        ttN = {D: tt(N) for D, N in Ns}
        for C, M in Ms:
            tM = tt(M)
            for D, N in Ns:
                stats["pairs"] += 1
                if tM & ~ttN[D]:
                    continue
                stats["valid"] += 1
                ok, path, cnt = reachable(M, N, limit=limit)
                if verbose:
                    print(f"  z={names[k]} C={C:b} D={D:b}: valid; derivable={ok} (explored {cnt})", flush=True)
                if ok:
                    results.append((k, C, D, M, N, path))
    return results, stats
