"""Repeat the small-n search with switch alone (no medial).

usage: python3 switchonly.py 2 3 4 5
For every valid linear inference on n atoms, checks that whenever it has a
single-zigzag derivation in {s, ai↓, ai↑} it is already switch-derivable.
Also checks that inference (1.2) has no single-zigzag derivation with switch alone.
"""
import sys
import webs, layered, smalln
from run_all import mk, M8

_orig = webs.ms_steps
def s_only(adj):
    for r, h, info in _orig(adj):
        if r == "s":
            yield r, h, info
layered.ms_steps = s_only
smalln.ms_steps = s_only

names, P, Q = mk(*M8["(1.2)"])
print("(1.2) single-zigzag with switch only, via atoms:",
      [names[k] for k in range(len(names)) if layered.layered(P, Q, k)[0]] or "none")
for n in map(int, sys.argv[1:]):
    stats, hits = smalln.run(n)
    print(f"n = {n}: valid {stats['valid']}, s-derivable {stats['derivable']}, "
          f"zigzag-derivable but not s-derivable {stats['zigzag']}  ({stats['secs']}s)", flush=True)
