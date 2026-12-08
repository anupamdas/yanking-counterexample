(** * Formulas, rules and derivations

    Negation-free, unit-free formulas over atoms (natural numbers).
    [N true] is conjunction and [N false] is disjunction; sharing one
    constructor halves most case analyses. *)

From Coq Require Import List Bool Arith Permutation Relations.
Import ListNotations.

Inductive fm : Type :=
| V : nat -> fm
| N : bool -> fm -> fm -> fm.

Notation A := (N true).   (* conjunction *)
Notation O := (N false).  (* disjunction *)

Fixpoint eval (s : nat -> bool) (f : fm) : bool :=
  match f with
  | V n => s n
  | N b f g => if b then eval s f && eval s g else eval s f || eval s g
  end.

Fixpoint atoms (f : fm) : list nat :=
  match f with
  | V n => [n]
  | N _ f g => atoms f ++ atoms g
  end.

(** A formula is linear if no atom occurs twice. *)
Definition linear (f : fm) : Prop := NoDup (atoms f).

(** ** Associativity and commutativity *)

Inductive ac : fm -> fm -> Prop :=
| ac_refl  : forall f, ac f f
| ac_sym   : forall f g, ac f g -> ac g f
| ac_trans : forall f g h, ac f g -> ac g h -> ac f h
| ac_comm  : forall b f g, ac (N b f g) (N b g f)
| ac_assoc : forall b f g h, ac (N b (N b f g) h) (N b f (N b g h))
| ac_cong  : forall b f f' g g', ac f f' -> ac g g' -> ac (N b f g) (N b f' g').

(** ** Rules, applied anywhere inside a formula *)

Inductive ctx (R : fm -> fm -> Prop) : fm -> fm -> Prop :=
| ctx_top : forall f g, R f g -> ctx R f g
| ctx_l   : forall b f f' h, ctx R f f' -> ctx R (N b f h) (N b f' h)
| ctx_r   : forall b f f' h, ctx R f f' -> ctx R (N b h f) (N b h f').

(** switch:  A ∧ (B ∨ C) → (A ∧ B) ∨ C *)
Inductive rs : fm -> fm -> Prop :=
| rs_intro : forall a b c, rs (A a (O b c)) (O (A a b) c).

(** medial:  (A ∧ B) ∨ (C ∧ D) → (A ∨ C) ∧ (B ∨ D) *)
Inductive rm : fm -> fm -> Prop :=
| rm_intro : forall a b c d, rm (O (A a b) (A c d)) (A (O a c) (O b d)).

(** Atomic identity and cut in their unit-free forms
    C → C ∧ (p ∨ q)   and   D ∨ (p ∧ q) → D.
    The atom [q] plays the role of the negation of [p]. *)
Inductive aid (p q : nat) : fm -> fm -> Prop :=
| aid_intro : forall c, aid p q c (A c (O (V p) (V q))).

Inductive aiu (p q : nat) : fm -> fm -> Prop :=
| aiu_intro : forall d, aiu p q (O d (A (V p) (V q))) d.

(** One step of a {s,m}-derivation modulo AC, and derivations. *)
Definition sm_step (f g : fm) : Prop := ac f g \/ ctx rs f g \/ ctx rm f g.
Definition sm_deriv : fm -> fm -> Prop := clos_refl_trans fm sm_step.

(** A derivation in {s, m, ai↓, ai↑} modulo AC with exactly one identity,
    introducing [ao ∨ ab], and exactly one cut, on [a ∧ ab], where [a] is an
    atom of the premise.  Its atomic flow is straight edges plus one zigzag:
    a (premise) → cut ← ab ← identity → ao (conclusion). *)
Definition zigzag_derivation (P Q : fm) (a ao ab : nat) : Prop :=
  exists P1 M N1 N2,
    sm_deriv P P1 /\ ctx (aid ao ab) P1 M /\ sm_deriv M N1 /\
    ctx (aiu a ab) N1 N2 /\ sm_deriv N2 Q.

(** Renaming an atom. *)
Fixpoint rename (x y : nat) (f : fm) : fm :=
  match f with
  | V n => V (if Nat.eqb n x then y else n)
  | N b f g => N b (rename x y f) (rename x y g)
  end.
