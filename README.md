# Zigzags that cannot be yanked

A derivation in deep inference that uses only **switch**, **medial**, one atomic
**identity** and one atomic **cut**, where identity and cut are connected in the
atomic flow (a *zigzag*), but no derivation with the same premise and conclusion
has the *yanked* flow, i.e. the flow with the zigzag straightened into a single edge.

The yanked inference is inference (1.2) of Das and Rice, *Enumerating independent
linear inferences* (LMCS 2023), on eight atoms:

```
(z ∨ (w ∧ a)) ∧ ((x ∧ x′) ∨ ((y ∨ y′) ∧ z′))  →  ((z ∨ (w ∧ x)) ∧ (x′ ∨ y)) ∨ ((a ∨ y′) ∧ z′)
```

The note explains the example and why it cannot be yanked, even modulo all valid
linear equations. It also explains why eight atoms is optimal once trivial inferences
are set aside, and it reports exhaustive searches for single-zigzag derivations of
the known minimal switch–medial-independent inferences.

**Anupam Das, with Claude (Anthropic).** Claude carried out the computer searches and the
Rocq mechanisation, and helped prepare the note, under the guidance of Anupam Das, who
takes responsibility for the contents.

## Contents

| Path | What it is |
|---|---|
| `note/zigzag-note.tex`, `note/zigzag-note.pdf` | The note (4 pages). |
| `rocq/` | Rocq mechanisation of the unit-free results. |
| `search/` | Python scripts for the exhaustive searches in §3 of the note. |

## The Rocq development

`rocq/theories/`:

| File | Contents |
|---|---|
| `Syntax.v` | Formulas, AC as an inductive congruence, switch, medial, atomic identity and cut in context, `sm_deriv`, `zigzag_derivation`. |
| `ACNorm.v` | A verified AC normaliser (`ac_by_norm`), used to discharge AC steps by computation. |
| `Webs.v` | Relation webs: AC invariance, soundness, the effect of a switch/medial step on the web, and the clique lemma `clique_eval`. |
| `Example.v` | The main results. |
| `Summary.v` | Statements of the main results, with `Print Assumptions`. |

Main results in `Example.v`:

- `zigzag_exists : zigzag_derivation P Qo 2 8 9` — the derivation of the note, with one identity and one cut forming a zigzag;
- `P_Q_valid` — the yanked inference `P → Q` is valid;
- `P_not_sm_derivable : ~ sm_deriv P Q` — no {switch, medial}-derivation modulo AC;
- `not_yankable` — the conjunction of the first and third;
- `ten_atom_derivable` — Corollary 3 of the note.

All of them are closed under the global context, so they use no axioms. The
non-derivability proof keeps the invariant "the web of the current formula is the
web of `P`, or it has a countermodel for `Q`". Each switch or medial redex in a
formula with the web of `P` is captured by a finite code; a `vm_compute`
certificate (`check_s_ok`, `check_m_ok`) covers every code.

The passage to formulas with units (Das–Rice, Prop. 2.18) and the optimality
statement (Prop. 4 of the note) rest on published results and are not mechanised.

Build:

```
cd rocq && make
```

This takes about 4 minutes, almost all of it the two certificate checks. It was tested
with Coq 8.18 and with Rocq 9.3 plus Stdlib 9.2; under Rocq 9 the build prints deprecation
warnings only. The code uses only the standard library (`List`, `Bool`, `Arith`, `Lia`,
`Permutation`, `Relations`).

## The search scripts

Pure Python 3, no dependencies. Formulas are handled as relation webs (cographs).

```
cd search
python3 run_all.py M8 M9 PHP      # Table 1 of the note
python3 switchonly.py 2 3 4 5     # the "switch alone" observation
```

- `webs.py`: webs, switch/medial steps modulo AC, pruned breadth-first search.
- `zigzag.py`, `layered.py`: single-zigzag search. `layered.py` places the identity and cut anywhere.
- `run_all.py`: the minimal independent inferences of Das–Rice (8 and 9 atoms) and the 3–2 pigeonhole inference.
- `smalln.py`: all valid linear inferences on few atoms.
- `switchonly.py`: the same searches with medial removed.

## References

- A. Das. Rewriting with linear inferences in propositional logic. RTA 2013, LIPIcs 21, 158–173.
- A. Das and A. Rice. Enumerating independent linear inferences. LMCS 19(2):11, 2023. arXiv:2111.05209.
- A. Guglielmi and T. Gundersen. Normalisation control in deep inference via atomic flows. LMCS 4(1:9), 2008.

## Licence

The Rocq code and the search scripts are released under the MIT licence (see `LICENSE`).
The note (`note/`) is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
