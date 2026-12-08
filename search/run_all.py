import sys, time
from webs import parse, vars_of, web_of_tree, tt, implies, nontrivial, ms_steps, reachable, to_str
from layered import layered

def dual_str(s):
    return s.translate(str.maketrans({"&": "|", "|": "&"}))

def mk(lhs, rhs):
    tl, tr = parse(lhs), parse(rhs)
    names = sorted(set(vars_of(tl)))
    assert sorted(vars_of(tl)) == names, "LHS not linear"
    assert sorted(vars_of(tr)) == names, "RHS has different variables"
    idx = {v: i for i, v in enumerate(names)}
    n = len(names)
    return names, web_of_tree(tl, idx, n), web_of_tree(tr, idx, n)

M8 = {
 "(1.1)": ("(z | (w & w')) & ((x & x') | ((y | y') & z'))",
           "(z & (x | y)) | ((w | y') & ((w' & x') | z'))"),
 "(1.2)": ("(z | (w & w')) & ((x & x') | ((y | y') & z'))",
           "((z | (w & x)) & (x' | y)) | ((w' | y') & z')"),
 "(1.3)": ("((w & w') | (x & x')) & ((y & y') | (z & z'))",
           "(w & y) | ((x | (w' & z')) & ((x' & y') | z))"),
}
M8["dual(1.3)"] = (dual_str(M8["(1.3)"][1]), dual_str(M8["(1.3)"][0]))

L71 = "((x & x') | x'') & ((y & (y' | y'')) | (z & (z' | z'')))"
L74 = "((w & (x | x')) | w') & ((y & y') | (z & (z' | z'')))"
M9 = {
 "(7.1)": (L71, "((z | y'') & (x'' | (x' & z'))) | ((x | y') & (y | z''))"),
 "(7.2)": (L71, "((z | y'') & (x'' | z')) | ((x' | y') & (y | (x & z'')))"),
 "(7.3)": (L71, "(y & (x | y')) | ((z & (x' | z')) | (x'' & (y'' | z'')))"),
 "(7.4)": (L74, "((w' | (w & (x | y))) & (y' | z')) | (z & (x' | z''))"),
 "(7.5)": (L74, "((w' | (x' & y)) & (y' | z')) | ((x | z) & (w | z''))"),
}
for key in list(M9):
    l, r = M9[key]
    M9["dual" + key] = (dual_str(r), dual_str(l))

PHP = {"(3.1)": ("(z | (w & w')) & (y | y') & (u | u') & ((x & x') | z')",
                 "(z & (x | y)) | (u & x') | (w' & u') | ((w | y') & z')")}

SANITY = {
 "switch": ("x & (y | z)", "(x & y) | z"),
 "medial": ("(w & x) | (y & z)", "(w | y) & (x | z)"),
}

def report(key, lhs, rhs, verbose=False):
    names, P, Q = mk(lhs, rhs)
    n = len(names)
    succ = {h for _, h, _ in ms_steps(P)}
    surv = [h for h in succ if implies(h, Q)]
    ms = reachable(P, Q)[0]
    line = (f"{key:11s} n={n} valid={implies(P, Q)} nontrivial={nontrivial(P, Q)} "
            f"one-step succ={len(succ)} (imply Q: {len(surv)}) {{s,m}}-derivable={ms}")
    print(line, flush=True)
    t0 = time.time()
    hits = {}
    for k in range(n):
        found, info = layered(P, Q, k)
        if found:
            hits[names[k]] = info
        if verbose:
            print(f"     atom {names[k]}: {found} sizes={info.get('sizes')}", flush=True)
    print(f"     single-zigzag derivable via atoms: {sorted(hits) or 'none'}  ({time.time()-t0:.1f}s)", flush=True)
    for a, info in hits.items():
        print(f"       {a}: {len(info['identity_placements'])} identity placements, "
              f"{len(info['cut_placements'])} cut placements, shortest {len(info['path'])-1} steps, "
              f"states {info['sizes']}", flush=True)
    return names, P, Q, hits

if __name__ == "__main__":
    groups = {"sanity": SANITY, "M8": M8, "M9": M9, "PHP": PHP}
    for g in sys.argv[1:]:
        print(f"===== {g}", flush=True)
        for key, (l, r) in groups[g].items():
            report(key, l, r)
