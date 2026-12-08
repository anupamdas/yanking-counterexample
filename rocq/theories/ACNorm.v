(** * A normaliser for AC, used to discharge AC steps by computation

    [norm] flattens nested conjunctions/disjunctions and sorts the
    operands.  We only need soundness: [ac f (norm f)], so that
    [norm f = norm g] implies [ac f g]. *)

From Coq Require Import List Bool Arith Permutation.
From Zigzag Require Import Syntax.
Import ListNotations.

Fixpoint enc (f : fm) : list nat :=
  match f with
  | V n => [0; n]
  | N b f g => (if b then 1 else 2) :: enc f ++ enc g ++ [3]
  end.

Fixpoint lex (l1 l2 : list nat) : bool :=
  match l1, l2 with
  | [], _ => true
  | _ :: _, [] => false
  | x :: l1', y :: l2' => if Nat.ltb x y then true else if Nat.eqb x y then lex l1' l2' else false
  end.

Definition fle (f g : fm) : bool := lex (enc f) (enc g).

Fixpoint insert (x : fm) (l : list fm) : list fm :=
  match l with
  | [] => [x]
  | y :: l' => if fle x y then x :: l else y :: insert x l'
  end.

Fixpoint isort (l : list fm) : list fm :=
  match l with
  | [] => []
  | x :: l' => insert x (isort l')
  end.

Lemma insert_perm x l : Permutation (insert x l) (x :: l).
Proof.
  induction l as [|y l IH]; simpl; [reflexivity|].
  destruct (fle x y); [reflexivity|].
  rewrite IH. apply perm_swap.
Qed.

Lemma isort_perm l : Permutation (isort l) l.
Proof.
  induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite insert_perm. now apply perm_skip.
Qed.

Fixpoint rebuild (b : bool) (l : list fm) : fm :=
  match l with
  | [] => V 0
  | [x] => x
  | x :: l' => N b x (rebuild b l')
  end.

Fixpoint fl (b : bool) (f : fm) : list fm :=
  match f with
  | V n => [V n]
  | N b' f1 f2 =>
      if Bool.eqb b b' then fl b f1 ++ fl b f2
      else [rebuild b' (isort (fl b' f1 ++ fl b' f2))]
  end.

Definition norm (f : fm) : fm :=
  match f with
  | V n => V n
  | N b f1 f2 => rebuild b (isort (fl b f1 ++ fl b f2))
  end.

Lemma fl_nonempty b f : fl b f <> [].
Proof.
  induction f as [n|b' f1 IH1 f2 IH2]; simpl; [discriminate|].
  destruct (Bool.eqb b b'); [|discriminate].
  destruct (fl b f1); [contradiction|discriminate].
Qed.

Lemma rebuild_cons b x l : l <> [] -> rebuild b (x :: l) = N b x (rebuild b l).
Proof. destruct l; [contradiction|reflexivity]. Qed.

Lemma ac_rebuild_app b l1 l2 :
  l1 <> [] -> l2 <> [] -> ac (N b (rebuild b l1) (rebuild b l2)) (rebuild b (l1 ++ l2)).
Proof.
  intros H1 H2. induction l1 as [|x l1 IH]; [contradiction|].
  destruct l1 as [|y l1].
  - change ([x] ++ l2) with (x :: l2). change (rebuild b [x]) with x.
    rewrite rebuild_cons by assumption. apply ac_refl.
  - change ((x :: y :: l1) ++ l2) with (x :: ((y :: l1) ++ l2)).
    rewrite (rebuild_cons b x (y :: l1)) by discriminate.
    rewrite (rebuild_cons b x ((y :: l1) ++ l2)) by discriminate.
    eapply ac_trans; [apply ac_assoc|].
    apply ac_cong; [apply ac_refl|]. apply IH. discriminate.
Qed.

Lemma ac_rebuild_perm b l l' : Permutation l l' -> l <> [] -> ac (rebuild b l) (rebuild b l').
Proof.
  induction 1 as [|x l l' Hp IH|x y l|l l' l'' H1 IH1 H2 IH2]; intros Hne.
  - apply ac_refl.
  - destruct l as [|z l].
    + apply Permutation_nil in Hp. subst. apply ac_refl.
    + assert (l' <> []) by (intro E; subst; apply Permutation_sym, Permutation_nil in Hp; discriminate).
      rewrite (rebuild_cons b x (z :: l)) by discriminate.
      rewrite (rebuild_cons b x l') by assumption.
      apply ac_cong; [apply ac_refl|]. apply IH. discriminate.
  - destruct l as [|z l].
    + simpl. apply ac_comm.
    + rewrite (rebuild_cons b y (x :: z :: l)) by discriminate.
      rewrite (rebuild_cons b x (z :: l)) by discriminate.
      rewrite (rebuild_cons b x (y :: z :: l)) by discriminate.
      rewrite (rebuild_cons b y (z :: l)) by discriminate.
      eapply ac_trans; [apply ac_sym, ac_assoc|].
      eapply ac_trans; [apply ac_cong; [apply ac_comm|apply ac_refl]|].
      apply ac_assoc.
  - eapply ac_trans; [apply IH1; assumption|].
    apply IH2. intro E; subst. apply Permutation_sym, Permutation_nil in H1. contradiction.
Qed.

Lemma ac_fl b f : ac f (rebuild b (fl b f)).
Proof.
  revert b. induction f as [n|b' f1 IH1 f2 IH2]; intro b; simpl; [apply ac_refl|].
  destruct (Bool.eqb b b') eqn:E.
  - apply Bool.eqb_prop in E. subst b'.
    eapply ac_trans; [apply ac_cong; [apply IH1|apply IH2]|].
    apply ac_rebuild_app; apply fl_nonempty.
  - simpl.
    eapply ac_trans; [apply ac_cong; [apply (IH1 b')|apply (IH2 b')]|].
    eapply ac_trans; [apply ac_rebuild_app; apply fl_nonempty|].
    apply ac_rebuild_perm.
    + apply Permutation_sym, isort_perm.
    + destruct (fl b' f1) eqn:F; [now apply fl_nonempty in F|discriminate].
Qed.

Lemma ac_norm f : ac f (norm f).
Proof.
  destruct f as [n|b f1 f2]; simpl; [apply ac_refl|].
  eapply ac_trans; [apply ac_cong; [apply (ac_fl b f1)|apply (ac_fl b f2)]|].
  eapply ac_trans; [apply ac_rebuild_app; apply fl_nonempty|].
  apply ac_rebuild_perm.
  - apply Permutation_sym, isort_perm.
  - destruct (fl b f1) eqn:F; [now apply fl_nonempty in F|discriminate].
Qed.

Theorem ac_by_norm f g : norm f = norm g -> ac f g.
Proof.
  intro E. eapply ac_trans; [apply ac_norm|]. rewrite E. apply ac_sym, ac_norm.
Qed.
