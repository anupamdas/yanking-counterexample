(** * Main results, and a check that they rest on no axioms *)

From Zigzag Require Import Syntax Example.

Check zigzag_exists : zigzag_derivation P Qo 2 8 9.
Check P_Q_valid : forall s, eval s P = true -> eval s Q = true.
Check P_not_sm_derivable : ~ sm_deriv P Q.
Check not_yankable : zigzag_derivation P Qo 2 8 9 /\ ~ sm_deriv P (rename 8 2 Qo).
Check ten_atom_derivable : sm_deriv (A P (O ao ab)) (O Qo (A a ab)).

Print Assumptions not_yankable.
Print Assumptions ten_atom_derivable.
Print Assumptions P_Q_valid.
