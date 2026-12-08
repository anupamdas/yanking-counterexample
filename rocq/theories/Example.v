(** * The eight-atom zigzag that cannot be yanked

    Atoms: z = 0, w = 1, a = 2, x = 3, x' = 4, y = 5, y' = 6, z' = 7.
    The identity introduces a° = 8 and ā = 9.

    - [zigzag_exists]: a derivation P → Q° in {s, m, ai↓, ai↑} modulo AC with
      one identity and one cut forming a zigzag on a (derivation (1) of the note);
    - [P_Q_valid]: the yanked inference P → Q is valid;
    - [P_not_sm_derivable]: P → Q has no {s, m}-derivation modulo AC
      (Theorem 2 of the note, unit-free part);
    - [ten_atom_derivable]: P ∧ (c ∨ b) → Q[c/a] ∨ (a ∧ b) is {s,m}-derivable
      (Corollary 3), with c = 8 and b = 9. *)

From Coq Require Import List Bool Arith Lia Permutation Relations.
From Zigzag Require Import Syntax ACNorm Webs.
Import ListNotations.

Definition z := V 0.  Definition w := V 1.  Definition a := V 2.  Definition x := V 3.
Definition x' := V 4. Definition y := V 5.  Definition y' := V 6. Definition z' := V 7.
Definition ao := V 8. Definition ab := V 9.

(** (z ∨ (w ∧ a)) ∧ ((x ∧ x') ∨ ((y ∨ y') ∧ z')) *)
Definition P : fm := A (O z (A w a)) (O (A x x') (A (O y y') z')).
(** ((z ∨ (w ∧ x)) ∧ (x' ∨ y)) ∨ ((a ∨ y') ∧ z') *)
Definition Q : fm := O (A (O z (A w x)) (O x' y)) (A (O a y') z').
(** The same conclusion with the identity's copy a° of a. *)
Definition Qo : fm := rename 2 8 Q.

(** ** Tactics for concrete derivations *)

Ltac solve_ctx :=
  first [ apply ctx_top; constructor
        | apply ctx_l; solve_ctx
        | apply ctx_r; solve_ctx ].

Lemma by_ac f g : norm f = norm g -> sm_deriv f g.
Proof. intro E. apply rt_step. left. now apply ac_by_norm. Qed.

Lemma by_rs f g : ctx rs f g -> sm_deriv f g.
Proof. intro H. apply rt_step. right. now left. Qed.

Lemma by_rm f g : ctx rm f g -> sm_deriv f g.
Proof. intro H. apply rt_step. right. now right. Qed.

Ltac ac_to t := apply rt_trans with (y := t); [apply by_ac; vm_compute; reflexivity|].
Ltac s_to t := apply rt_trans with (y := t); [apply by_rs; solve_ctx|].
Ltac m_to t := apply rt_trans with (y := t); [apply by_rm; solve_ctx|].

(** ** The zigzag derivation (derivation (1) of the note) *)

Definition R := A z' (O ao y').

Theorem zigzag_exists : zigzag_derivation P Qo 2 8 9.
Proof.
  exists P,
    (A (O z (A w a)) (O (A x x') (A (O (A y (O ao ab)) y') z'))),
    (O (A (O (A w (O x (A a ab))) z) (O x' y)) R),
    (O (A (O (A w x) z) (O x' y)) R).
  repeat split.
  - apply rt_refl.
  - (* ai↓ beside y *) unfold P, y. solve_ctx.
  - (* y ∧ (ā ∨ a°) → (y ∧ ā) ∨ a° *)
    ac_to (A (O z (A w a)) (O (A x x') (A (O (A y (O ab ao)) y') z'))).
    s_to  (A (O z (A w a)) (O (A x x') (A (O (O (A y ab) ao) y') z'))).
    (* z' ∧ ((y ∧ ā) ∨ (a° ∨ y')) → (z' ∧ (a° ∨ y')) ∨ (y ∧ ā) *)
    ac_to (A (O z (A w a)) (O (A x x') (A z' (O (O ao y') (A y ab))))).
    s_to  (A (O z (A w a)) (O (A x x') (O (A z' (O ao y')) (A y ab)))).
    (* (z ∨ (w ∧ a)) ∧ ((x ∧ x') ∨ (y ∧ ā) ∨ R) → ((z ∨ (w ∧ a)) ∧ ((x ∧ x') ∨ (y ∧ ā))) ∨ R *)
    ac_to (A (O z (A w a)) (O (O (A x x') (A y ab)) R)).
    s_to  (O (A (O z (A w a)) (O (A x x') (A y ab))) R).
    (* medial: (x ∧ x') ∨ (ā ∧ y) → (x ∨ ā) ∧ (x' ∨ y) *)
    ac_to (O (A (O z (A w a)) (O (A x x') (A ab y))) R).
    m_to  (O (A (O z (A w a)) (A (O x ab) (O x' y))) R).
    (* (x ∨ ā) ∧ ((w ∧ a) ∨ z) → ((x ∨ ā) ∧ (w ∧ a)) ∨ z *)
    ac_to (O (A (A (O x ab) (O (A w a) z)) (O x' y)) R).
    s_to  (O (A (O (A (O x ab) (A w a)) z) (O x' y)) R).
    (* a ∧ (ā ∨ x) → (a ∧ ā) ∨ x *)
    ac_to (O (A (O (A w (A a (O ab x))) z) (O x' y)) R).
    s_to  (O (A (O (A w (O (A a ab) x)) z) (O x' y)) R).
    apply by_ac. vm_compute. reflexivity.
  - (* ai↑ on a ∧ ā *) solve_ctx.
  - apply by_ac. vm_compute. reflexivity.
Qed.

(** The yanked inference is P → Q: renaming a° back to a in Q° gives Q. *)
Lemma yank_Qo : rename 8 2 Qo = Q.
Proof. reflexivity. Qed.

(** ** Validity of the yanked inference *)

Theorem P_Q_valid : forall s, eval s P = true -> eval s Q = true.
Proof.
  intro s. unfold P, Q, z, w, a, x, x', y, y', z'. simpl.
  destruct (s 0), (s 1), (s 2), (s 3), (s 4), (s 5), (s 6), (s 7); simpl; congruence.
Qed.

(** ** Corollary 3: a ten-atom {s,m}-derivable inference *)

Theorem ten_atom_derivable : sm_deriv (A P (O ao ab)) (O Qo (A a ab)).
Proof.
  (* move ao ∨ ab inwards, next to y *)
  ac_to (A (O z (A w a)) (A (O ao ab) (O (A (O y y') z') (A x x')))).
  s_to  (A (O z (A w a)) (O (A (O ao ab) (A (O y y') z')) (A x x'))).
  ac_to (A (O z (A w a)) (O (A (A (O ao ab) (O y y')) z') (A x x'))).
  s_to  (A (O z (A w a)) (O (A (O (A (O ao ab) y) y') z') (A x x'))).
  (* lines 2-8 of derivation (1), with b for ā and c for a° *)
  ac_to (A (O z (A w a)) (O (A x x') (A (O (A y (O ab ao)) y') z'))).
  s_to  (A (O z (A w a)) (O (A x x') (A (O (O (A y ab) ao) y') z'))).
  ac_to (A (O z (A w a)) (O (A x x') (A z' (O (O ao y') (A y ab))))).
  s_to  (A (O z (A w a)) (O (A x x') (O (A z' (O ao y')) (A y ab)))).
  ac_to (A (O z (A w a)) (O (O (A x x') (A y ab)) R)).
  s_to  (O (A (O z (A w a)) (O (A x x') (A y ab))) R).
  ac_to (O (A (O z (A w a)) (O (A x x') (A ab y))) R).
  m_to  (O (A (O z (A w a)) (A (O x ab) (O x' y))) R).
  ac_to (O (A (A (O x ab) (O (A w a) z)) (O x' y)) R).
  s_to  (O (A (O (A (O x ab) (A w a)) z) (O x' y)) R).
  ac_to (O (A (O (A w (A a (O ab x))) z) (O x' y)) R).
  s_to  (O (A (O (A w (O (A a ab) x)) z) (O x' y)) R).
  (* move a ∧ ab out to top level *)
  ac_to (O (A (O (A w (O x (A a ab))) z) (O x' y)) R).
  s_to  (O (A (O (O (A w x) (A a ab)) z) (O x' y)) R).
  ac_to (O (A (O x' y) (O (O z (A w x)) (A a ab))) R).
  s_to  (O (O (A (O x' y) (O z (A w x))) (A a ab)) R).
  apply by_ac. vm_compute. reflexivity.
Qed.

(** ** Non-derivability: a finite certificate over relation webs *)

Definition U : list nat := seq 0 8.

Lemma atoms_P : atoms P = U.
Proof. reflexivity. Qed.

Definition oeqb (u v : option bool) : bool :=
  match u, v with
  | Some p, Some q => Bool.eqb p q
  | None, None => true
  | _, _ => false
  end.

Lemma oeqb_eq u v : oeqb u v = true <-> u = v.
Proof.
  destruct u as [p|], v as [q|]; simpl; split; intro H; try congruence.
  - apply Bool.eqb_prop in H. now subst.
  - inversion H. apply Bool.eqb_reflx.
Qed.

Definition neb (S : list nat) : bool := match S with [] => false | _ => true end.

Section Checks.
  Variable W : nat -> nat -> option bool.

  Definition allvb (S T : list nat) (v : option bool) : bool :=
    forallb (fun p => forallb (fun q => oeqb (W p q) v) T) S.

  Definition modb (S : list nat) : bool :=
    match S with
    | [] => true
    | q0 :: _ => forallb (fun r => inb r S || forallb (fun q => oeqb (W r q) (W r q0)) S) U
    end.

  Definition cond_s (la lb lc : list nat) : bool :=
    neb la && neb lb && neb lc &&
    allvb la lb (Some true) && allvb la lc (Some true) && allvb lb lc (Some false) &&
    modb la && modb lb && modb lc && modb (lb ++ lc) && modb (la ++ lb ++ lc).

  Definition cond_m (la lb lc ld : list nat) : bool :=
    neb la && neb lb && neb lc && neb ld &&
    allvb la lb (Some true) && allvb lc ld (Some true) && allvb (la ++ lb) (lc ++ ld) (Some false) &&
    modb la && modb lb && modb lc && modb ld &&
    modb (la ++ lb) && modb (lc ++ ld) && modb (la ++ lb ++ lc ++ ld).
End Checks.

(** [K] is a maximal clique of the web [W'] on [U]. *)
Definition is_mc (W' : nat -> nat -> option bool) (K : list nat) : bool :=
  forallb (fun p => forallb (fun q => Nat.eqb p q || oeqb (W' p q) (Some true)) K) K &&
  forallb (fun q => inb q K || existsb (fun p => oeqb (W' p q) (Some false)) K) U.

Fixpoint powerset (l : list nat) : list (list nat) :=
  match l with
  | [] => [[]]
  | h :: t => let p := powerset t in map (cons h) p ++ p
  end.

(** Some maximal clique of [W'] is true while [Q] is false. *)
Definition witness (W' : nat -> nat -> option bool) : bool :=
  existsb (fun K => is_mc W' K && negb (eval (fun n => inb n K) Q)) (powerset U).

Fixpoint codes (k n : nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S n' => flat_map (fun c => map (cons c) (codes k n')) (seq 0 k)
  end.

Definition setk (code : list nat) (j : nat) : list nat := filter (fun p => Nat.eqb (nth p code 0) j) U.

Definition mods_s (W : nat -> nat -> option bool) la lc : nat -> nat -> option bool :=
  fun p q => if cross la lc p q then Some false else W p q.

Definition mods_m (W : nat -> nat -> option bool) la lb lc ld : nat -> nat -> option bool :=
  fun p q => if cross la ld p q || cross lb lc p q then Some true else W p q.

Definition check_s (W : nat -> nat -> option bool) : bool :=
  forallb (fun code =>
    let la := setk code 1 in let lb := setk code 2 in let lc := setk code 3 in
    if cond_s W la lb lc then witness (mods_s W la lc) else true) (codes 4 8).

Definition check_m (W : nat -> nat -> option bool) : bool :=
  forallb (fun code =>
    let la := setk code 1 in let lb := setk code 2 in let lc := setk code 3 in let ld := setk code 4 in
    if cond_m W la lb lc ld then witness (mods_m W la lb lc ld) else true) (codes 5 8).

(** The web of P, tabulated. *)
Definition lookup (t : list (list (option bool))) (p q : nat) : option bool := nth q (nth p t []) None.
Definition WPt : list (list (option bool)) := map (fun p => map (fun q => conn P p q) U) U.

Lemma check_s_ok : check_s (lookup WPt) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma check_m_ok : check_m (lookup WPt) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lookup_ok : forall p q, In p U -> In q U -> lookup WPt p q = conn P p q.
Proof.
  assert (H : forallb (fun p => forallb (fun q => oeqb (lookup WPt p q) (conn P p q)) U) U = true)
    by (vm_compute; reflexivity).
  intros p q Hp Hq. rewrite forallb_forall in H. specialize (H p Hp).
  rewrite forallb_forall in H. apply oeqb_eq. auto.
Qed.

(** *** From the certificate to the proof *)

Lemma codes_complete k n l : length l = n -> (forall c, In c l -> c < k) -> In l (codes k n).
Proof.
  revert l. induction n as [|n IH]; intros l Hl Hc; simpl.
  - destruct l; [now left|discriminate].
  - destruct l as [|c l]; [discriminate|]. apply in_flat_map. exists c. split.
    + apply in_seq. split; [lia|]. simpl. apply Hc. now left.
    + apply in_map. apply IH; [now inversion Hl|]. intros c' H. apply Hc. now right.
Qed.

Lemma powerset_incl l K : In K (powerset l) -> incl K l.
Proof.
  revert K. induction l as [|h t IH]; simpl; intros K H.
  - destruct H as [<-|[]]. intros q [].
  - apply in_app_or in H as [H|H].
    + apply in_map_iff in H as [K' [<- H]]. intros q [<-|Hq]; [now left|right]. now apply (IH K').
    + intros q Hq. right. now apply (IH K).
Qed.

Lemma inb_ext l l' : (forall q, In q l <-> In q l') -> forall q, inb q l = inb q l'.
Proof.
  intros E q. destruct (inb q l) eqn:H; symmetry.
  - apply inb_In. apply E. now apply inb_In.
  - apply inb_false. rewrite <- E. now apply inb_false.
Qed.

Lemma In_U q : In q U <-> q < 8.
Proof. unfold U. rewrite in_seq. lia. Qed.

Lemma nth_map_U (g : nat -> nat) q : q < 8 -> nth q (map g U) 0 = g q.
Proof.
  intro H. unfold U. rewrite nth_indep with (d' := g 0) by (rewrite map_length, seq_length; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

(** The sets of a code built from given sets. *)
Definition code_of (ls : list (list nat)) : list nat :=
  map (fun q => let fix go (ls : list (list nat)) (j : nat) :=
                    match ls with [] => 0 | l :: ls' => if inb q l then j else go ls' (S j) end
                in go ls 1) U.

Lemma allvb_true W S T v : (forall p q, In p S -> In q T -> W p q = v) -> allvb W S T v = true.
Proof.
  intro H. apply forallb_forall. intros p Hp. apply forallb_forall. intros q Hq. apply oeqb_eq. auto.
Qed.

Lemma modb_true W S : incl S U -> (forall r q q', In r U -> ~ In r S -> In q S -> In q' S -> W r q = W r q') ->
  modb W S = true.
Proof.
  intros _ H. destruct S as [|q0 S]; [reflexivity|]. cbv beta iota delta [modb]. apply forallb_forall. intros r Hr.
  destruct (inb r (q0 :: S)) eqn:E; [reflexivity|]. rewrite orb_false_l. apply forallb_forall. intros q Hq.
  apply oeqb_eq. apply H; auto. now apply inb_false. now left.
Qed.

Lemma neb_true (S : list nat) : S <> [] -> neb S = true.
Proof. destruct S; [contradiction|reflexivity]. Qed.

Lemma ne_ext (l l' : list nat) : (forall q, In q l <-> In q l') -> l <> [] -> l' <> [].
Proof. intros E H. destruct l as [|q l]; [contradiction|]. intro C. subst. apply (E q). now left. Qed.

Lemma witness_sound W' :
  witness W' = true ->
  exists K, incl K U /\
    (forall p q, In p K -> In q K -> p <> q -> W' p q = Some true) /\
    (forall q, In q U -> ~ In q K -> exists p, In p K /\ W' p q = Some false) /\
    eval (fun n => inb n K) Q = false.
Proof.
  unfold witness. rewrite existsb_exists. intros [K [HK H]].
  apply andb_true_iff in H as [Hmc HQ]. apply negb_true_iff in HQ.
  unfold is_mc in Hmc. apply andb_true_iff in Hmc as [Hc Hm].
  exists K. repeat split.
  - now apply powerset_incl.
  - intros p q Hp Hq Hpq. rewrite forallb_forall in Hc. specialize (Hc p Hp).
    rewrite forallb_forall in Hc. specialize (Hc q Hq). apply orb_true_iff in Hc as [Hc|Hc].
    + apply Nat.eqb_eq in Hc. contradiction.
    + now apply oeqb_eq.
  - intros q Hq HqK. rewrite forallb_forall in Hm. specialize (Hm q Hq).
    apply orb_true_iff in Hm as [Hm|Hm]; [apply inb_In in Hm; contradiction|].
    apply existsb_exists in Hm as [p [Hp E]]. exists p. split; [assumption|]. now apply oeqb_eq.
  - assumption.
Qed.

(** Turning the witness for the modified web into a countermodel for a
    successor [G] of a formula with the web of P. *)
Lemma countermodel G W' :
  linear G -> Permutation (atoms G) U ->
  (forall p q, In p U -> In q U -> conn G p q = W' p q) ->
  witness W' = true ->
  exists s, eval s G = true /\ eval s Q = false.
Proof.
  intros LG PG EG Hw. destruct (witness_sound _ Hw) as [K [KU [Kc [Km KQ]]]].
  exists (fun n => inb n K). split; [|assumption].
  apply (clique_eval _ _ K LG).
  - intros q Hq. apply (Permutation_in _ (Permutation_sym PG)). auto.
  - intros q Hq. now apply inb_In.
  - intros p q Hp Hq Hpq. rewrite EG by auto. auto.
  - intros q Hq HqK. assert (HqU : In q U) by exact (Permutation_in _ PG Hq).
    destruct (Km q HqU HqK) as [p [Hp E]]. exists p. split; [assumption|]. rewrite EG by auto. assumption.
Qed.

Ltac split_and :=
  repeat match goal with |- andb _ _ = true => apply andb_true_intro; split end.

Section Bridge.
  Variables F G : fm.
  Hypothesis LF : linear F.
  Hypothesis PF : Permutation (atoms F) U.
  Hypothesis WF : forall p q, conn F p q = conn P p q.

  Let W := lookup WPt.

  Lemma WF' : forall p q, In p U -> In q U -> conn F p q = W p q.
  Proof. intros p q Hp Hq. unfold W. rewrite lookup_ok by assumption. apply WF. Qed.

  Lemma inU p : In p (atoms F) -> In p U.
  Proof. intro H. exact (Permutation_in _ PF H). Qed.

  Lemma inF p : In p U -> In p (atoms F).
  Proof. intro H. exact (Permutation_in _ (Permutation_sym PF) H). Qed.

  (** A set [l] of atoms of [F] and the corresponding set of a code. *)
  Lemma setk_iff (code : list nat) j (l : list nat) :
    incl l U -> (forall q, q < 8 -> nth q code 0 = j <-> In q l) ->
    forall q, In q (setk code j) <-> In q l.
  Proof.
    intros Hl Hc q. unfold setk. rewrite filter_In, Nat.eqb_eq. split.
    - intros [HqU E]. apply Hc; [now apply In_U|assumption].
    - intro H. split; [now apply Hl|]. apply Hc; [apply In_U; now apply Hl|assumption].
  Qed.

  Lemma all_v_transfer S T S' T' v :
    incl S U -> incl T U -> (forall q, In q S' <-> In q S) -> (forall q, In q T' <-> In q T) ->
    all_v (conn F) S T v -> forall p q, In p S' -> In q T' -> W p q = v.
  Proof.
    intros HS HT ES ET H p q Hp Hq. apply ES in Hp. apply ET in Hq.
    rewrite <- WF' by auto. auto.
  Qed.

  Lemma module_transfer S S' :
    incl S U -> (forall q, In q S' <-> In q S) ->
    module (conn F) (atoms F) S ->
    forall r q q', In r U -> ~ In r S' -> In q S' -> In q' S' -> W r q = W r q'.
  Proof.
    intros HS ES H r q q' Hr HrS Hq Hq'. apply ES in Hq. apply ES in Hq'.
    rewrite <- !WF' by auto. apply H; auto using inF. intro I. apply HrS. now apply ES.
  Qed.

  Lemma s_successor : ctx rs F G -> exists s, eval s G = true /\ eval s Q = false.
  Proof.
    intro H. destruct (ctx_rs_spec _ _ H LF) as [la [lb [lc [Sh Ef]]]].
    destruct Sh as [[Na [Nb Nc]] [Sa [Sb Sc]] [Dab [Dac Dbc]] [Eab [Eac Ebc]] [Ma [Mb [Mc [Mbc Mabc]]]]].
    assert (Ua : incl la U) by (intros q Hq; apply inU; auto).
    assert (Ub : incl lb U) by (intros q Hq; apply inU; auto).
    assert (Uc : incl lc U) by (intros q Hq; apply inU; auto).
    pose (code := map (fun q => if inb q la then 1 else if inb q lb then 2 else if inb q lc then 3 else 0) U).
    assert (Hcode : forall q, q < 8 -> nth q code 0 =
              (if inb q la then 1 else if inb q lb then 2 else if inb q lc then 3 else 0))
      by (intros q Hq; unfold code; now rewrite nth_map_U).
    assert (E1 : forall q, In q (setk code 1) <-> In q la).
    { apply setk_iff; [assumption|]. intros q Hq. rewrite Hcode by assumption.
      (destruct (in_dec Nat.eq_dec q la) as [i1|i1]; [try rewrite (proj2 (inb_In q la) i1)|try rewrite (proj2 (inb_false q la) i1)]);
      (destruct (in_dec Nat.eq_dec q lb) as [i2|i2]; [try rewrite (proj2 (inb_In q lb) i2)|try rewrite (proj2 (inb_false q lb) i2)]);
      (destruct (in_dec Nat.eq_dec q lc) as [i3|i3]; [try rewrite (proj2 (inb_In q lc) i3)|try rewrite (proj2 (inb_false q lc) i3)]);
      simpl; unfold disj in *; split; intro Hx; try tauto; try reflexivity; try discriminate; exfalso; eauto. }
    assert (E2 : forall q, In q (setk code 2) <-> In q lb).
    { apply setk_iff; [assumption|]. intros q Hq. rewrite Hcode by assumption.
      (destruct (in_dec Nat.eq_dec q la) as [i1|i1]; [try rewrite (proj2 (inb_In q la) i1)|try rewrite (proj2 (inb_false q la) i1)]);
      (destruct (in_dec Nat.eq_dec q lb) as [i2|i2]; [try rewrite (proj2 (inb_In q lb) i2)|try rewrite (proj2 (inb_false q lb) i2)]);
      (destruct (in_dec Nat.eq_dec q lc) as [i3|i3]; [try rewrite (proj2 (inb_In q lc) i3)|try rewrite (proj2 (inb_false q lc) i3)]);
      simpl; unfold disj in *; split; intro Hx; try tauto; try reflexivity; try discriminate; exfalso; eauto. }
    assert (E3 : forall q, In q (setk code 3) <-> In q lc).
    { apply setk_iff; [assumption|]. intros q Hq. rewrite Hcode by assumption.
      (destruct (in_dec Nat.eq_dec q la) as [i1|i1]; [try rewrite (proj2 (inb_In q la) i1)|try rewrite (proj2 (inb_false q la) i1)]);
      (destruct (in_dec Nat.eq_dec q lb) as [i2|i2]; [try rewrite (proj2 (inb_In q lb) i2)|try rewrite (proj2 (inb_false q lb) i2)]);
      (destruct (in_dec Nat.eq_dec q lc) as [i3|i3]; [try rewrite (proj2 (inb_In q lc) i3)|try rewrite (proj2 (inb_false q lc) i3)]);
      simpl; unfold disj in *; split; intro Hx; try tauto; try reflexivity; try discriminate; exfalso; eauto. }
    assert (Happ : forall l1 l1' l2 l2' : list nat, (forall q, In q l1' <-> In q l1) -> (forall q, In q l2' <-> In q l2) ->
              forall q, In q (l1' ++ l2') <-> In q (l1 ++ l2))
      by (intros l1 l1' l2 l2' A1 A2 q; rewrite !in_app_iff, A1, A2; tauto).
    assert (Hcond : cond_s W (setk code 1) (setk code 2) (setk code 3) = true).
    { unfold cond_s. split_and.
      - apply neb_true. eapply ne_ext; [|exact Na]. intro q. now rewrite E1.
      - apply neb_true. eapply ne_ext; [|exact Nb]. intro q. now rewrite E2.
      - apply neb_true. eapply ne_ext; [|exact Nc]. intro q. now rewrite E3.
      - apply allvb_true. eapply (all_v_transfer la lb); eauto.
      - apply allvb_true. eapply (all_v_transfer la lc); eauto.
      - apply allvb_true. eapply (all_v_transfer lb lc); eauto.
      - apply modb_true; [intros q Hq; apply Ua, E1, Hq|]. eapply (module_transfer la); eauto.
      - apply modb_true; [intros q Hq; apply Ub, E2, Hq|]. eapply (module_transfer lb); eauto.
      - apply modb_true; [intros q Hq; apply Uc, E3, Hq|]. eapply (module_transfer lc); eauto.
      - apply modb_true; [intros q Hq; apply in_app_or in Hq as [Hq|Hq]; [apply Ub, E2, Hq|apply Uc, E3, Hq]|].
        eapply (module_transfer (lb ++ lc)); [apply incl_app; assumption|apply Happ; assumption|exact Mbc].
      - apply modb_true; [intros q Hq; rewrite !in_app_iff in Hq;
          destruct Hq as [Hq|[Hq|Hq]]; [apply Ua, E1, Hq|apply Ub, E2, Hq|apply Uc, E3, Hq]|].
        eapply (module_transfer (la ++ lb ++ lc)); [apply incl_app3; assumption|intro q; apply Happ; [assumption|apply Happ; assumption]|exact Mabc]. }
    assert (Hcode_in : In code (codes 4 8)).
    { apply codes_complete; [unfold code, U; now rewrite map_length, seq_length|].
      intros c Hc. unfold code in Hc. apply in_map_iff in Hc as [q [<- _]].
      destruct (inb q la), (inb q lb), (inb q lc); lia. }
    pose proof check_s_ok as Hchk. unfold check_s in Hchk. rewrite forallb_forall in Hchk.
    specialize (Hchk code Hcode_in). change (lookup WPt) with W in Hchk. cbv beta zeta in Hchk. rewrite Hcond in Hchk.
    apply (countermodel G (mods_s W (setk code 1) (setk code 3))); auto.
    - exact (Permutation_NoDup (ctx_atoms _ _ _ rs_atoms H) LF).
    - exact (Permutation_trans (Permutation_sym (ctx_atoms _ _ _ rs_atoms H)) PF).
    - intros p q Hp Hq. rewrite (Ef p q). unfold mods_s, cross.
      rewrite (inb_ext _ _ E1 p), (inb_ext _ _ E1 q), (inb_ext _ _ E3 p), (inb_ext _ _ E3 q).
      destruct ((inb p la && inb q lc) || (inb p lc && inb q la)); [reflexivity|].
      now apply WF'.
  Qed.

  Lemma m_successor : ctx rm F G -> exists s, eval s G = true /\ eval s Q = false.
  Proof.
    intro H. destruct (ctx_rm_spec _ _ H LF) as [la [lb [lc [ld [Sh Ef]]]]].
    destruct Sh as [[Na [Nb [Nc Nd]]] [Sa [Sb [Sc Sd]]] [Dab [Dac [Dad [Dbc [Dbd Dcd]]]]]
                    [Eab [Ecd Eabcd]] [Ma [Mb [Mc [Md [Mab [Mcd Mabcd]]]]]]].
    assert (Ua : incl la U) by (intros q Hq; apply inU; auto).
    assert (Ub : incl lb U) by (intros q Hq; apply inU; auto).
    assert (Uc : incl lc U) by (intros q Hq; apply inU; auto).
    assert (Ud : incl ld U) by (intros q Hq; apply inU; auto).
    pose (code := map (fun q => if inb q la then 1 else if inb q lb then 2 else
                                if inb q lc then 3 else if inb q ld then 4 else 0) U).
    assert (Hcode : forall q, q < 8 -> nth q code 0 =
              (if inb q la then 1 else if inb q lb then 2 else if inb q lc then 3 else if inb q ld then 4 else 0))
      by (intros q Hq; unfold code; now rewrite nth_map_U).
    assert (Ek : forall j l, incl l U ->
               (forall q, q < 8 -> (if inb q la then 1 else if inb q lb then 2 else
                                   if inb q lc then 3 else if inb q ld then 4 else 0) = j <-> In q l) ->
               forall q, In q (setk code j) <-> In q l).
    { intros j l Hl Hj. apply setk_iff; [assumption|]. intros q Hq. rewrite Hcode by assumption. now apply Hj. }
    assert (Hsplit : forall q,
      (In q la /\ ~ In q lb /\ ~ In q lc /\ ~ In q ld) \/ (~ In q la /\ In q lb /\ ~ In q lc /\ ~ In q ld) \/
      (~ In q la /\ ~ In q lb /\ In q lc /\ ~ In q ld) \/ (~ In q la /\ ~ In q lb /\ ~ In q lc /\ In q ld) \/
      (~ In q la /\ ~ In q lb /\ ~ In q lc /\ ~ In q ld)).
    { intro q. destruct (in_dec Nat.eq_dec q la), (in_dec Nat.eq_dec q lb),
                         (in_dec Nat.eq_dec q lc), (in_dec Nat.eq_dec q ld);
        unfold disj in *; try (exfalso; eauto; fail); tauto. }
    assert (Hval : forall q, (if inb q la then 1 else if inb q lb then 2 else
                              if inb q lc then 3 else if inb q ld then 4 else 0) =
              (if in_dec Nat.eq_dec q la then 1 else if in_dec Nat.eq_dec q lb then 2 else
               if in_dec Nat.eq_dec q lc then 3 else if in_dec Nat.eq_dec q ld then 4 else 0)).
    { intro q. repeat match goal with |- context [inb q ?l] =>
        destruct (inb q l) eqn:?; [rewrite inb_In in *|rewrite inb_false in *] end;
      repeat match goal with |- context [in_dec Nat.eq_dec q ?l] => destruct (in_dec Nat.eq_dec q l) end;
      tauto || reflexivity. }
    assert (E1 : forall q, In q (setk code 1) <-> In q la).
    { apply Ek; [assumption|]. intros q _. rewrite Hval.
      destruct (Hsplit q) as [[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[? [? [? ?]]]]]]];
      repeat match goal with |- context [in_dec Nat.eq_dec q ?l] => destruct (in_dec Nat.eq_dec q l) end;
      split; intro; try tauto; discriminate. }
    assert (E2 : forall q, In q (setk code 2) <-> In q lb).
    { apply Ek; [assumption|]. intros q _. rewrite Hval.
      destruct (Hsplit q) as [[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[? [? [? ?]]]]]]];
      repeat match goal with |- context [in_dec Nat.eq_dec q ?l] => destruct (in_dec Nat.eq_dec q l) end;
      split; intro; try tauto; discriminate. }
    assert (E3 : forall q, In q (setk code 3) <-> In q lc).
    { apply Ek; [assumption|]. intros q _. rewrite Hval.
      destruct (Hsplit q) as [[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[? [? [? ?]]]]]]];
      repeat match goal with |- context [in_dec Nat.eq_dec q ?l] => destruct (in_dec Nat.eq_dec q l) end;
      split; intro; try tauto; discriminate. }
    assert (E4 : forall q, In q (setk code 4) <-> In q ld).
    { apply Ek; [assumption|]. intros q _. rewrite Hval.
      destruct (Hsplit q) as [[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[[? [? [? ?]]]|[? [? [? ?]]]]]]];
      repeat match goal with |- context [in_dec Nat.eq_dec q ?l] => destruct (in_dec Nat.eq_dec q l) end;
      split; intro; try tauto; discriminate. }
    assert (Happ : forall l1 l1' l2 l2' : list nat, (forall q, In q l1' <-> In q l1) -> (forall q, In q l2' <-> In q l2) ->
              forall q, In q (l1' ++ l2') <-> In q (l1 ++ l2))
      by (intros l1 l1' l2 l2' A1 A2 q; rewrite !in_app_iff, A1, A2; tauto).
    assert (Iapp : forall l1 l2 : list nat, incl l1 U -> incl l2 U -> incl (l1 ++ l2) U) by (intros; now apply incl_app).
    assert (Hcond : cond_m W (setk code 1) (setk code 2) (setk code 3) (setk code 4) = true).
    { unfold cond_m. split_and.
      - apply neb_true. eapply ne_ext; [|exact Na]. intro q. now rewrite E1.
      - apply neb_true. eapply ne_ext; [|exact Nb]. intro q. now rewrite E2.
      - apply neb_true. eapply ne_ext; [|exact Nc]. intro q. now rewrite E3.
      - apply neb_true. eapply ne_ext; [|exact Nd]. intro q. now rewrite E4.
      - apply allvb_true. eapply (all_v_transfer la lb); eauto.
      - apply allvb_true. eapply (all_v_transfer lc ld); eauto.
      - apply allvb_true. eapply (all_v_transfer (la ++ lb) (lc ++ ld)); [apply Iapp; eassumption|apply Iapp; eassumption|
          apply Happ; eassumption|apply Happ; eassumption|exact Eabcd].
      - apply modb_true; [intros q Hq; apply Ua, E1, Hq|]. eapply (module_transfer la); eauto.
      - apply modb_true; [intros q Hq; apply Ub, E2, Hq|]. eapply (module_transfer lb); eauto.
      - apply modb_true; [intros q Hq; apply Uc, E3, Hq|]. eapply (module_transfer lc); eauto.
      - apply modb_true; [intros q Hq; apply Ud, E4, Hq|]. eapply (module_transfer ld); eauto.
      - apply modb_true; [intros q Hq; apply (Iapp la lb Ua Ub), (Happ la _ lb _ E1 E2), Hq|].
        eapply (module_transfer (la ++ lb)); [apply Iapp; eassumption|apply Happ; eassumption|exact Mab].
      - apply modb_true; [intros q Hq; apply (Iapp lc ld Uc Ud), (Happ lc _ ld _ E3 E4), Hq|].
        eapply (module_transfer (lc ++ ld)); [apply Iapp; eassumption|apply Happ; eassumption|exact Mcd].
      - assert (Eall : forall q, In q (setk code 1 ++ setk code 2 ++ setk code 3 ++ setk code 4) <->
                                In q (la ++ lb ++ lc ++ ld))
          by (intro q; repeat (apply Happ; [eassumption|]); assumption).
        assert (Uall : incl (la ++ lb ++ lc ++ ld) U) by (repeat apply Iapp; assumption).
        apply modb_true; [intros q Hq; apply Uall, Eall, Hq|].
        eapply (module_transfer (la ++ lb ++ lc ++ ld)); [exact Uall|exact Eall|exact Mabcd]. }
    assert (Hcode_in : In code (codes 5 8)).
    { apply codes_complete; [unfold code, U; now rewrite map_length, seq_length|].
      intros c Hc. unfold code in Hc. apply in_map_iff in Hc as [q [<- _]].
      destruct (inb q la), (inb q lb), (inb q lc), (inb q ld); lia. }
    pose proof check_m_ok as Hchk. unfold check_m in Hchk. rewrite forallb_forall in Hchk.
    specialize (Hchk code Hcode_in). change (lookup WPt) with W in Hchk. cbv beta zeta in Hchk. rewrite Hcond in Hchk.
    apply (countermodel G (mods_m W (setk code 1) (setk code 2) (setk code 3) (setk code 4))); auto.
    - exact (Permutation_NoDup (ctx_atoms _ _ _ rm_atoms H) LF).
    - exact (Permutation_trans (Permutation_sym (ctx_atoms _ _ _ rm_atoms H)) PF).
    - intros p q Hp Hq. rewrite (Ef p q). unfold mods_m, cross.
      rewrite (inb_ext _ _ E1 p), (inb_ext _ _ E1 q), (inb_ext _ _ E2 p), (inb_ext _ _ E2 q),
              (inb_ext _ _ E3 p), (inb_ext _ _ E3 q), (inb_ext _ _ E4 p), (inb_ext _ _ E4 q).
      match goal with |- (if ?c then _ else _) = (if ?c then _ else _) => destruct c; [reflexivity|] end.
      now apply WF'.
  Qed.
End Bridge.

(** *** The invariant *)

Definition Inv (F : fm) : Prop :=
  linear F /\ Permutation (atoms F) U /\
  ((forall p q, conn F p q = conn P p q) \/ exists s, eval s F = true /\ eval s Q = false).

Lemma Inv_step F G : sm_step F G -> Inv F -> Inv G.
Proof.
  intros H [LF [PF D]].
  destruct H as [H|[H|H]].
  - (* an AC step *)
    split; [exact (ac_linear _ _ H LF)|]. split; [exact (Permutation_trans (Permutation_sym (ac_atoms _ _ H)) PF)|].
    destruct D as [D|[s [E1 E2]]].
    + left. intros p q. rewrite <- (ac_conn _ _ H LF). apply D.
    + right. exists s. rewrite <- (ac_eval s _ _ H). auto.
  - split; [exact (Permutation_NoDup (ctx_atoms _ _ _ rs_atoms H) LF)|].
    split; [exact (Permutation_trans (Permutation_sym (ctx_atoms _ _ _ rs_atoms H)) PF)|].
    right. destruct D as [D|[s [E1 E2]]].
    + exact (s_successor F G LF PF D H).
    + exists s. split; [|assumption]. eapply ctx_sound; [apply rs_sound|exact H|exact E1].
  - split; [exact (Permutation_NoDup (ctx_atoms _ _ _ rm_atoms H) LF)|].
    split; [exact (Permutation_trans (Permutation_sym (ctx_atoms _ _ _ rm_atoms H)) PF)|].
    right. destruct D as [D|[s [E1 E2]]].
    + exact (m_successor F G LF PF D H).
    + exists s. split; [|assumption]. eapply ctx_sound; [apply rm_sound|exact H|exact E1].
Qed.

Lemma Inv_deriv F G : sm_deriv F G -> Inv F -> Inv G.
Proof. induction 1; eauto using Inv_step. Qed.

Lemma Inv_P : Inv P.
Proof.
  split; [|split; [rewrite atoms_P; reflexivity|left; reflexivity]].
  unfold linear. simpl. repeat constructor; simpl; intuition discriminate.
Qed.

Lemma not_Inv_Q : ~ Inv Q.
Proof.
  intros [_ [_ [D|[s [E1 E2]]]]]; [|congruence].
  specialize (D 3 5). vm_compute in D. discriminate.
Qed.

(** Theorem 2 (unit-free part): the yanked inference has no {s,m}-derivation. *)
Theorem P_not_sm_derivable : ~ sm_deriv P Q.
Proof. intro H. apply not_Inv_Q. exact (Inv_deriv _ _ H Inv_P). Qed.

(** Hence the zigzag of [zigzag_exists] cannot be yanked: a derivation with
    the yanked flow would use no atomic rule, i.e. it would be an
    {s,m}-derivation of the yanked inference. *)
Theorem not_yankable : zigzag_derivation P Qo 2 8 9 /\ ~ sm_deriv P (rename 8 2 Qo).
Proof. split; [exact zigzag_exists|rewrite yank_Qo; exact P_not_sm_derivable]. Qed.
