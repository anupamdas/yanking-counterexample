(** * Relation webs

    [conn f x y] is the connective at the least common ancestor of the atoms
    [x] and [y] in [f] ([Some true] for ∧, [Some false] for ∨, [None] if one
    of them does not occur).  For linear formulas this is the relation web of
    Straßburger and of Das–Rice; we only develop what the independence proof
    needs:
    - AC steps preserve atoms (up to permutation), truth values and webs;
    - switch and medial steps are sound and preserve atoms;
    - a switch/medial step changes the web in a prescribed way, and its
      redex leaves a trace in the web ("shape": edge and module conditions);
    - a linear formula is true whenever some maximal clique of its web is
      true ([clique_eval]). *)

From Coq Require Import List Bool Arith Lia Permutation.
From Zigzag Require Import Syntax.
Import ListNotations.

(** ** Membership *)

Definition inb (x : nat) (l : list nat) : bool := existsb (Nat.eqb x) l.

Lemma inb_In x l : inb x l = true <-> In x l.
Proof.
  unfold inb. rewrite existsb_exists. split.
  - intros [y [H E]]. apply Nat.eqb_eq in E. now subst.
  - intro H. exists x. split; [assumption|apply Nat.eqb_refl].
Qed.

Lemma inb_false x l : inb x l = false <-> ~ In x l.
Proof. rewrite <- inb_In. destruct (inb x l); split; congruence || auto. Qed.

Lemma inb_app x l1 l2 : inb x (l1 ++ l2) = inb x l1 || inb x l2.
Proof. unfold inb. apply existsb_app. Qed.

Lemma inb_perm x l l' : Permutation l l' -> inb x l = inb x l'.
Proof.
  intro H. destruct (inb x l) eqn:E; symmetry.
  - apply inb_In. apply inb_In in E. exact (Permutation_in _ H E).
  - apply inb_false. apply inb_false in E. intro I. apply E.
    exact (Permutation_in _ (Permutation_sym H) I).
Qed.

Lemma atoms_nonempty f : atoms f <> [].
Proof. induction f; simpl; [discriminate|]. destruct (atoms f1); [contradiction|discriminate]. Qed.

Lemma NoDup_app_disj (l1 l2 : list nat) :
  NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2 /\ (forall x, In x l1 -> In x l2 -> False).
Proof.
  induction l1 as [|a l1 IH]; simpl; intro H.
  - repeat split; [constructor|assumption|]. intros x [].
  - inversion H as [|? ? Hn Hd]; subst. destruct (IH Hd) as [H1 [H2 H3]].
    repeat split; [|assumption|].
    + constructor; [|assumption]. intro I. apply Hn. apply in_or_app. now left.
    + intros x [E|I] J; [subst|eauto]. apply Hn. apply in_or_app. now right.
Qed.

Lemma linear_N b f g :
  linear (N b f g) ->
  linear f /\ linear g /\ (forall x, inb x (atoms f) = true -> inb x (atoms g) = false).
Proof.
  unfold linear; simpl. intro H. destruct (NoDup_app_disj _ _ H) as [H1 [H2 H3]].
  repeat split; try assumption.
  intros x Hx. apply inb_false. apply inb_In in Hx. intro I. eauto.
Qed.

Lemma linear_N' b f g :
  linear (N b f g) -> forall x, inb x (atoms g) = true -> inb x (atoms f) = false.
Proof.
  intros H x Hx. destruct (linear_N _ _ _ H) as [_ [_ D]].
  destruct (inb x (atoms f)) eqn:E; [|reflexivity]. rewrite (D x E) in Hx. discriminate.
Qed.

(** ** Webs *)

Fixpoint conn (f : fm) (x y : nat) : option bool :=
  match f with
  | V _ => None
  | N b f1 f2 =>
      if (inb x (atoms f1) && inb y (atoms f2)) || (inb x (atoms f2) && inb y (atoms f1))
      then Some b
      else if inb x (atoms f1) && inb y (atoms f1) then conn f1 x y
      else if inb x (atoms f2) && inb y (atoms f2) then conn f2 x y
      else None
  end.

Lemma conn_out_l f x y : inb x (atoms f) = false -> conn f x y = None.
Proof.
  induction f as [n|b f1 IH1 f2 IH2]; simpl; [reflexivity|].
  rewrite inb_app. intro H. apply orb_false_iff in H as [H1 H2].
  rewrite H1, H2. reflexivity.
Qed.

Lemma conn_out_r f x y : inb y (atoms f) = false -> conn f x y = None.
Proof.
  induction f as [n|b f1 IH1 f2 IH2]; simpl; [reflexivity|].
  rewrite inb_app. intro H. apply orb_false_iff in H as [H1 H2].
  rewrite H1, H2. rewrite !andb_false_r. reflexivity.
Qed.

(** Computing [conn] on a node, given which side each atom lies on. *)
Ltac rw_inb :=
  repeat match goal with
  | H : inb ?x ?l = _ |- context [inb ?x ?l] => rewrite H
  end.

Section Node.
  Variables (b : bool) (f g : fm).
  Hypothesis Hl : linear (N b f g).

  Lemma conn_in_l x y :
    inb x (atoms f) = true -> inb y (atoms f) = true -> conn (N b f g) x y = conn f x y.
  Proof.
    intros Hx Hy. destruct (linear_N _ _ _ Hl) as [_ [_ D]].
    simpl. rewrite Hx, Hy, (D x Hx), (D y Hy). reflexivity.
  Qed.

  Lemma conn_in_r x y :
    inb x (atoms g) = true -> inb y (atoms g) = true -> conn (N b f g) x y = conn g x y.
  Proof.
    intros Hx Hy. pose proof (linear_N' _ _ _ Hl x Hx). pose proof (linear_N' _ _ _ Hl y Hy).
    simpl. rw_inb. reflexivity.
  Qed.

  Lemma conn_cross_lr x y :
    inb x (atoms f) = true -> inb y (atoms g) = true -> conn (N b f g) x y = Some b.
  Proof. intros Hx Hy. simpl. rewrite Hx, Hy. reflexivity. Qed.

  Lemma conn_cross_rl x y :
    inb x (atoms g) = true -> inb y (atoms f) = true -> conn (N b f g) x y = Some b.
  Proof. intros Hx Hy. simpl. rewrite Hx, Hy, orb_true_r. reflexivity. Qed.
End Node.

(** Case analysis on which side of a node an atom lies. *)
Lemma side b f g (Hl : linear (N b f g)) x :
  (inb x (atoms f) = true /\ inb x (atoms g) = false) \/
  (inb x (atoms f) = false /\ inb x (atoms g) = true) \/
  (inb x (atoms f) = false /\ inb x (atoms g) = false).
Proof.
  destruct (inb x (atoms f)) eqn:E1.
  - left. split; [reflexivity|]. destruct (linear_N _ _ _ Hl) as [_ [_ D]]. now apply D.
  - destruct (inb x (atoms g)); auto.
Qed.

(** ** AC steps *)

Lemma ac_atoms f g : ac f g -> Permutation (atoms f) (atoms g).
Proof.
  induction 1; simpl.
  - reflexivity.
  - now apply Permutation_sym.
  - eapply Permutation_trans; eassumption.
  - apply Permutation_app_comm.
  - rewrite app_assoc. reflexivity.
  - now apply Permutation_app.
Qed.

Lemma ac_linear f g : ac f g -> linear f -> linear g.
Proof. intros H L. exact (Permutation_NoDup (ac_atoms _ _ H) L). Qed.

Lemma ac_eval s f g : ac f g -> eval s f = eval s g.
Proof.
  induction 1 as [f|f g H IH|f g h H1 IH1 H2 IH2|b f g|b f g h|b f f' g g' H1 IH1 H2 IH2].
  - reflexivity.
  - now symmetry.
  - congruence.
  - simpl. destruct b; [apply andb_comm|apply orb_comm].
  - simpl. destruct b; symmetry; [apply andb_assoc|apply orb_assoc].
  - simpl. now rewrite IH1, IH2.
Qed.

Lemma ac_conn f g : ac f g -> linear f -> forall x y, conn f x y = conn g x y.
Proof.
  induction 1 as [f|f g H IH|f g h H1 IH1 H2 IH2|b f g|b f g h|b f f' g g' H1 IH1 H2 IH2];
    intros L x y.
  - reflexivity.
  - symmetry. apply IH. apply (ac_linear _ _ (ac_sym _ _ H) L).
  - rewrite (IH1 L). apply IH2. exact (ac_linear _ _ H1 L).
  - assert (L' : linear (N b g f)) by exact (ac_linear _ _ (ac_comm b f g) L).
    destruct (side _ _ _ L x) as [[X1 X2]|[[X1 X2]|[X1 X2]]];
    destruct (side _ _ _ L y) as [[Y1 Y2]|[[Y1 Y2]|[Y1 Y2]]];
    simpl; rw_inb; simpl; reflexivity.
  - assert (L' : linear (N b f (N b g h))) by exact (ac_linear _ _ (ac_assoc b f g h) L).
    unfold linear in L. simpl in L. rewrite <- app_assoc in L.
    destruct (NoDup_app_disj _ _ L) as [_ [Lgh D1]].
    destruct (NoDup_app_disj _ _ Lgh) as [_ [_ D2]].
    assert (Dfg : forall z, In z (atoms f) -> In z (atoms g) -> False)
      by (intros z Z1 Z2; apply (D1 z Z1); apply in_or_app; now left).
    assert (Dfh : forall z, In z (atoms f) -> In z (atoms h) -> False)
      by (intros z Z1 Z2; apply (D1 z Z1); apply in_or_app; now right).
    assert (Hcase : forall z,
      (inb z (atoms f) = true /\ inb z (atoms g) = false /\ inb z (atoms h) = false) \/
      (inb z (atoms f) = false /\ inb z (atoms g) = true /\ inb z (atoms h) = false) \/
      (inb z (atoms f) = false /\ inb z (atoms g) = false /\ inb z (atoms h) = true) \/
      (inb z (atoms f) = false /\ inb z (atoms g) = false /\ inb z (atoms h) = false)).
    { intro z.
      destruct (inb z (atoms f)) eqn:F; destruct (inb z (atoms g)) eqn:G;
        destruct (inb z (atoms h)) eqn:H; auto 10; exfalso;
        repeat match goal with Hb : inb _ _ = true |- _ => apply inb_In in Hb end; eauto. }
    destruct (Hcase x) as [[X1 [X2 X3]]|[[X1 [X2 X3]]|[[X1 [X2 X3]]|[X1 [X2 X3]]]]];
    destruct (Hcase y) as [[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[Y1 [Y2 Y3]]]]];
    simpl; rewrite ?inb_app; rw_inb; simpl; reflexivity.
  - assert (Lf : linear f) by apply (linear_N _ _ _ L).
    assert (Lg : linear g) by apply (linear_N _ _ _ L).
    pose proof (ac_atoms _ _ H1) as P1. pose proof (ac_atoms _ _ H2) as P2.
    simpl. rewrite <- (inb_perm x _ _ P1), <- (inb_perm y _ _ P1),
                   <- (inb_perm x _ _ P2), <- (inb_perm y _ _ P2).
    rewrite (IH1 Lf), (IH2 Lg). reflexivity.
Qed.

(** ** Switch and medial *)

Lemma rs_atoms f g : rs f g -> Permutation (atoms f) (atoms g).
Proof. destruct 1. simpl. rewrite app_assoc. reflexivity. Qed.

Lemma rm_atoms f g : rm f g -> Permutation (atoms f) (atoms g).
Proof.
  destruct 1 as [a b c d]. simpl. rewrite <- !app_assoc. apply Permutation_app_head.
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma ctx_atoms R f g :
  (forall f g, R f g -> Permutation (atoms f) (atoms g)) ->
  ctx R f g -> Permutation (atoms f) (atoms g).
Proof.
  intros HR. induction 1; simpl; auto.
  - now apply Permutation_app_tail.
  - now apply Permutation_app_head.
Qed.

Lemma ctx_sound R s f g :
  (forall f g, R f g -> eval s f = true -> eval s g = true) ->
  ctx R f g -> eval s f = true -> eval s g = true.
Proof.
  intros HR. induction 1 as [f g H|b f f' h H IH|b f f' h H IH]; intro E.
  - eauto.
  - simpl in *. destruct b.
    + apply andb_true_iff in E as [E1 E2]. now rewrite IH, E2.
    + apply orb_true_iff in E as [E1|E2]; [now rewrite IH|rewrite E2; apply orb_true_r].
  - simpl in *. destruct b.
    + apply andb_true_iff in E as [E1 E2]. now rewrite IH, E1.
    + apply orb_true_iff in E as [E1|E2]; [now rewrite E1|rewrite IH; [apply orb_true_r|assumption]].
Qed.

Lemma rs_sound s f g : rs f g -> eval s f = true -> eval s g = true.
Proof.
  destruct 1. simpl. destruct (eval s a), (eval s b), (eval s c); simpl; auto.
Qed.

Lemma rm_sound s f g : rm f g -> eval s f = true -> eval s g = true.
Proof.
  destruct 1. simpl. destruct (eval s a), (eval s b), (eval s c), (eval s d); simpl; auto.
Qed.

(** ** Shapes of redexes and effects of steps *)

Definition module (W : nat -> nat -> option bool) (U S : list nat) : Prop :=
  forall z y y', In z U -> ~ In z S -> In y S -> In y' S -> W z y = W z y'.

Definition cross (l1 l2 : list nat) (x y : nat) : bool :=
  (inb x l1 && inb y l2) || (inb x l2 && inb y l1).

Definition effect (f g : fm) (E : nat -> nat -> bool) (v : option bool) : Prop :=
  forall x y, conn g x y = if E x y then v else conn f x y.

Definition disj (l1 l2 : list nat) : Prop := forall x, In x l1 -> In x l2 -> False.

Definition all_v (W : nat -> nat -> option bool) (S T : list nat) (v : option bool) : Prop :=
  forall x y, In x S -> In y T -> W x y = v.

Record shape_s (W : nat -> nat -> option bool) (U la lb lc : list nat) : Prop := {
  ss_ne : la <> [] /\ lb <> [] /\ lc <> [];
  ss_sub : incl la U /\ incl lb U /\ incl lc U;
  ss_disj : disj la lb /\ disj la lc /\ disj lb lc;
  ss_edges : all_v W la lb (Some true) /\ all_v W la lc (Some true) /\ all_v W lb lc (Some false);
  ss_mod : module W U la /\ module W U lb /\ module W U lc /\
           module W U (lb ++ lc) /\ module W U (la ++ lb ++ lc)
}.

Record shape_m (W : nat -> nat -> option bool) (U la lb lc ld : list nat) : Prop := {
  sm_ne : la <> [] /\ lb <> [] /\ lc <> [] /\ ld <> [];
  sm_sub : incl la U /\ incl lb U /\ incl lc U /\ incl ld U;
  sm_disj : disj la lb /\ disj la lc /\ disj la ld /\ disj lb lc /\ disj lb ld /\ disj lc ld;
  sm_edges : all_v W la lb (Some true) /\ all_v W lc ld (Some true) /\
             all_v W (la ++ lb) (lc ++ ld) (Some false);
  sm_mod : module W U la /\ module W U lb /\ module W U lc /\ module W U ld /\
           module W U (la ++ lb) /\ module W U (lc ++ ld) /\ module W U (la ++ lb ++ lc ++ ld)
}.

(** Lifting through a context: inside a subformula nothing changes. *)

Lemma all_v_lift_l b f h S T v :
  linear (N b f h) -> incl S (atoms f) -> incl T (atoms f) ->
  all_v (conn f) S T v -> all_v (conn (N b f h)) S T v.
Proof.
  intros L HS HT H x y Hx Hy. rewrite conn_in_l by (assumption || apply inb_In; auto).
  now apply H.
Qed.

Lemma all_v_lift_r b f h S T v :
  linear (N b h f) -> incl S (atoms f) -> incl T (atoms f) ->
  all_v (conn f) S T v -> all_v (conn (N b h f)) S T v.
Proof.
  intros L HS HT H x y Hx Hy. rewrite conn_in_r by (assumption || apply inb_In; auto).
  now apply H.
Qed.

Lemma module_lift_l b f h S :
  linear (N b f h) -> incl S (atoms f) ->
  module (conn f) (atoms f) S -> module (conn (N b f h)) (atoms (N b f h)) S.
Proof.
  intros L HS M z y y' Hz HzS Hy Hy'.
  assert (Iy : inb y (atoms f) = true) by (apply inb_In; auto).
  assert (Iy' : inb y' (atoms f) = true) by (apply inb_In; auto).
  simpl in Hz. apply in_app_or in Hz as [Hz|Hz].
  - assert (Iz : inb z (atoms f) = true) by (apply inb_In; auto).
    rewrite !conn_in_l by assumption. now apply M.
  - assert (Iz : inb z (atoms h) = true) by (apply inb_In; auto).
    rewrite !conn_cross_rl by assumption. reflexivity.
Qed.

Lemma module_lift_r b f h S :
  linear (N b h f) -> incl S (atoms f) ->
  module (conn f) (atoms f) S -> module (conn (N b h f)) (atoms (N b h f)) S.
Proof.
  intros L HS M z y y' Hz HzS Hy Hy'.
  assert (Iy : inb y (atoms f) = true) by (apply inb_In; auto).
  assert (Iy' : inb y' (atoms f) = true) by (apply inb_In; auto).
  simpl in Hz. apply in_app_or in Hz as [Hz|Hz].
  - assert (Iz : inb z (atoms h) = true) by (apply inb_In; auto).
    rewrite !conn_cross_lr by assumption. reflexivity.
  - assert (Iz : inb z (atoms f) = true) by (apply inb_In; auto).
    rewrite !conn_in_r by assumption. now apply M.
Qed.

Lemma effect_lift_l b f g h E v :
  linear (N b f h) -> Permutation (atoms f) (atoms g) ->
  (forall x y, E x y = true -> inb x (atoms f) = true /\ inb y (atoms f) = true) ->
  effect f g E v -> effect (N b f h) (N b g h) E v.
Proof.
  intros L P HE Hef x y. simpl.
  rewrite <- (inb_perm x _ _ P), <- (inb_perm y _ _ P).
  destruct (linear_N _ _ _ L) as [_ [_ D]].
  destruct (inb x (atoms f)) eqn:X; destruct (inb y (atoms f)) eqn:Y.
  - rewrite (D x X), (D y Y). simpl. apply Hef.
  - assert (E x y = false) as -> by (destruct (E x y) eqn:Ex; [apply HE in Ex; intuition congruence|reflexivity]).
    reflexivity.
  - assert (E x y = false) as -> by (destruct (E x y) eqn:Ex; [apply HE in Ex; intuition congruence|reflexivity]).
    reflexivity.
  - assert (E x y = false) as -> by (destruct (E x y) eqn:Ex; [apply HE in Ex; intuition congruence|reflexivity]).
    reflexivity.
Qed.

Lemma effect_lift_r b f g h E v :
  linear (N b h f) -> Permutation (atoms f) (atoms g) ->
  (forall x y, E x y = true -> inb x (atoms f) = true /\ inb y (atoms f) = true) ->
  effect f g E v -> effect (N b h f) (N b h g) E v.
Proof.
  intros L P HE Hef x y. simpl.
  rewrite <- (inb_perm x _ _ P), <- (inb_perm y _ _ P).
  destruct (inb x (atoms f)) eqn:X; destruct (inb y (atoms f)) eqn:Y.
  - rewrite (linear_N' _ _ _ L x X), (linear_N' _ _ _ L y Y). simpl. apply Hef.
  - assert (E x y = false) as -> by (destruct (E x y) eqn:Ex; [apply HE in Ex; intuition congruence|reflexivity]).
    reflexivity.
  - assert (E x y = false) as -> by (destruct (E x y) eqn:Ex; [apply HE in Ex; intuition congruence|reflexivity]).
    reflexivity.
  - assert (E x y = false) as -> by (destruct (E x y) eqn:Ex; [apply HE in Ex; intuition congruence|reflexivity]).
    reflexivity.
Qed.

Lemma incl_atoms_l b f h : incl (atoms f) (atoms (N b f h)).
Proof. intros x H. simpl. apply in_or_app. now left. Qed.

Lemma incl_atoms_r b f h : incl (atoms f) (atoms (N b h f)).
Proof. intros x H. simpl. apply in_or_app. now right. Qed.

Lemma incl_app3 {X} (l1 l2 l3 U : list X) : incl l1 U -> incl l2 U -> incl l3 U -> incl (l1 ++ l2 ++ l3) U.
Proof. intros. repeat apply incl_app; assumption. Qed.

Lemma cross_in l1 l2 U x y :
  incl l1 U -> incl l2 U -> cross l1 l2 x y = true -> inb x U = true /\ inb y U = true.
Proof.
  unfold cross. intros H1 H2 H. apply orb_true_iff in H as [H|H]; apply andb_true_iff in H as [Hx Hy];
    apply inb_In in Hx, Hy; split; apply inb_In; auto.
Qed.

(** The redex of a switch step and its effect on the web. *)

Ltac lin_split L :=
  let L1 := fresh "L" in let L2 := fresh "L" in let D := fresh "D" in
  destruct (linear_N _ _ _ L) as [L1 [L2 D]].

Lemma top_rs a b c :
  linear (A a (O b c)) ->
  shape_s (conn (A a (O b c))) (atoms (A a (O b c))) (atoms a) (atoms b) (atoms c) /\
  effect (A a (O b c)) (O (A a b) c) (cross (atoms a) (atoms c)) (Some false).
Proof.
  intro L. pose proof L as L0. unfold linear in L0. simpl in L0.
  destruct (NoDup_app_disj _ _ L0) as [_ [Lbc Da]].
  destruct (NoDup_app_disj _ _ Lbc) as [_ [_ Dbc]].
  assert (Lr : linear (O b c)) by apply (linear_N _ _ _ L).
  assert (Dab : disj (atoms a) (atoms b)) by (intros z Z1 Z2; apply (Da z Z1); apply in_or_app; now left).
  assert (Dac : disj (atoms a) (atoms c)) by (intros z Z1 Z2; apply (Da z Z1); apply in_or_app; now right).
  assert (Hcase : forall z,
    (inb z (atoms a) = true /\ inb z (atoms b) = false /\ inb z (atoms c) = false) \/
    (inb z (atoms a) = false /\ inb z (atoms b) = true /\ inb z (atoms c) = false) \/
    (inb z (atoms a) = false /\ inb z (atoms b) = false /\ inb z (atoms c) = true) \/
    (inb z (atoms a) = false /\ inb z (atoms b) = false /\ inb z (atoms c) = false)).
  { intro z. destruct (inb z (atoms a)) eqn:F; destruct (inb z (atoms b)) eqn:G;
      destruct (inb z (atoms c)) eqn:H; auto 10; exfalso;
      repeat match goal with Hb : inb _ _ = true |- _ => apply inb_In in Hb end; eauto. }
  split; [split|].
  - repeat split; apply atoms_nonempty.
  - split; [|split]; intros z Z; simpl; apply in_or_app.
    + now left.
    + right; apply in_or_app; now left.
    + right; apply in_or_app; now right.
  - repeat split; [exact Dab|exact Dac|exact Dbc].
  - repeat split; intros x y Hx Hy; apply inb_In in Hx, Hy;
      destruct (Hcase x) as [[X1 [X2 X3]]|[[X1 [X2 X3]]|[[X1 [X2 X3]]|[X1 [X2 X3]]]]]; try congruence;
      destruct (Hcase y) as [[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[Y1 [Y2 Y3]]]]]; try congruence;
      simpl; rewrite ?inb_app; rw_inb; reflexivity.
  - repeat split; intros z y y' Hz HzS Hy Hy'; simpl in Hz; rewrite <- inb_In in Hz; simpl in Hz;
      rewrite ?inb_app in Hz; rewrite ?in_app_iff in Hy, Hy', HzS; rewrite <- ?inb_In in Hy, Hy', HzS;
      destruct (Hcase z) as [[X1 [X2 X3]]|[[X1 [X2 X3]]|[[X1 [X2 X3]]|[X1 [X2 X3]]]]];
      rw_inb; simpl in *; try discriminate; try (exfalso; tauto);
      destruct (Hcase y) as [[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[Y1 [Y2 Y3]]]]];
      rw_inb; simpl in *; try discriminate; try (exfalso; intuition congruence);
      destruct (Hcase y') as [[Z1 [Z2 Z3]]|[[Z1 [Z2 Z3]]|[[Z1 [Z2 Z3]]|[Z1 [Z2 Z3]]]]];
      rw_inb; simpl in *; try discriminate; try (exfalso; intuition congruence);
      simpl; rewrite ?inb_app; rw_inb; reflexivity.
  - intros x y. unfold cross.
    destruct (Hcase x) as [[X1 [X2 X3]]|[[X1 [X2 X3]]|[[X1 [X2 X3]]|[X1 [X2 X3]]]]];
    destruct (Hcase y) as [[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[[Y1 [Y2 Y3]]|[Y1 [Y2 Y3]]]]];
    simpl; rewrite ?inb_app; rw_inb; simpl; reflexivity.
Qed.

Lemma ctx_rs_spec f g :
  ctx rs f g -> linear f ->
  exists la lb lc, shape_s (conn f) (atoms f) la lb lc /\ effect f g (cross la lc) (Some false).
Proof.
  induction 1 as [f g H|b f f' h H IH|b f f' h H IH]; intro L.
  - destruct H as [a b c]. exists (atoms a), (atoms b), (atoms c). now apply top_rs.
  - destruct (linear_N _ _ _ L) as [Lf _].
    destruct (IH Lf) as [la [lb [lc [[Ne [Sa [Sb Sc]] Dj [Eab [Eac Ebc]] [Ma [Mb [Mc [Mbc Mabc]]]]] Ef]]]].
    exists la, lb, lc. split; [split|].
    + exact Ne.
    + repeat split; eapply incl_tran; eauto using incl_atoms_l.
    + exact Dj.
    + repeat split; apply all_v_lift_l; auto using incl_app.
    + repeat split; apply module_lift_l; auto using incl_app, incl_app3.
    + apply effect_lift_l; auto.
      * exact (ctx_atoms _ _ _ rs_atoms H).
      * intros x y Hxy. apply (cross_in _ _ _ _ _ Sa Sc Hxy).
  - destruct (linear_N _ _ _ L) as [_ [Lf _]].
    destruct (IH Lf) as [la [lb [lc [[Ne [Sa [Sb Sc]] Dj [Eab [Eac Ebc]] [Ma [Mb [Mc [Mbc Mabc]]]]] Ef]]]].
    exists la, lb, lc. split; [split|].
    + exact Ne.
    + repeat split; eapply incl_tran; eauto using incl_atoms_r.
    + exact Dj.
    + repeat split; apply all_v_lift_r; auto using incl_app.
    + repeat split; apply module_lift_r; auto using incl_app, incl_app3.
    + apply effect_lift_r; auto.
      * exact (ctx_atoms _ _ _ rs_atoms H).
      * intros x y Hxy. apply (cross_in _ _ _ _ _ Sa Sc Hxy).
Qed.

(** ** Maximal cliques *)

Lemma clique_eval s f K :
  linear f -> incl K (atoms f) ->
  (forall x, In x K -> s x = true) ->
  (forall x y, In x K -> In y K -> x <> y -> conn f x y = Some true) ->
  (forall y, In y (atoms f) -> ~ In y K -> exists x, In x K /\ conn f x y = Some false) ->
  eval s f = true.
Proof.
  revert K. induction f as [n|b f1 IH1 f2 IH2]; intros K L Hs Ht Hc Hm.
  - simpl. destruct (in_dec Nat.eq_dec n K) as [I|I]; [now apply Ht|].
    destruct (Hm n (or_introl eq_refl) I) as [x [_ C]]. discriminate.
  - destruct (linear_N _ _ _ L) as [L1 [L2 D]].
    pose (K1 := filter (fun x => inb x (atoms f1)) K).
    pose (K2 := filter (fun x => inb x (atoms f2)) K).
    assert (side_of : forall x, In x K -> inb x (atoms f1) = true \/ inb x (atoms f2) = true).
    { intros x Hx. apply Hs in Hx. simpl in Hx. apply in_app_or in Hx as [Hx|Hx]; [left|right]; now apply inb_In. }
    destruct b.
    + (* conjunction: both sides true *)
      assert (E1 : eval s f1 = true).
      { apply (IH1 K1); auto.
        - intros x Hx. apply filter_In in Hx as [_ Hx]. now apply inb_In.
        - intros x Hx. apply filter_In in Hx as [Hx _]. auto.
        - intros x y Hx Hy Hxy. apply filter_In in Hx as [Hx Ix], Hy as [Hy Iy].
          rewrite <- (conn_in_l _ _ _ L) by assumption. auto.
        - intros y Hy HyK. assert (Iy : inb y (atoms f1) = true) by now apply inb_In.
          assert (HyK' : ~ In y K) by (intro I; apply HyK; apply filter_In; auto).
          destruct (Hm y (in_or_app _ _ _ (or_introl Hy)) HyK') as [x [Hx C]].
          destruct (side_of x Hx) as [Ix|Ix].
          * exists x. split; [apply filter_In; auto|]. now rewrite <- (conn_in_l _ _ _ L).
          * rewrite conn_cross_rl in C by assumption. discriminate. }
      assert (E2 : eval s f2 = true).
      { apply (IH2 K2); auto.
        - intros x Hx. apply filter_In in Hx as [_ Hx]. now apply inb_In.
        - intros x Hx. apply filter_In in Hx as [Hx _]. auto.
        - intros x y Hx Hy Hxy. apply filter_In in Hx as [Hx Ix], Hy as [Hy Iy].
          rewrite <- (conn_in_r _ _ _ L) by assumption. auto.
        - intros y Hy HyK. assert (Iy : inb y (atoms f2) = true) by now apply inb_In.
          assert (HyK' : ~ In y K) by (intro I; apply HyK; apply filter_In; auto).
          destruct (Hm y (in_or_app _ _ _ (or_intror Hy)) HyK') as [x [Hx C]].
          destruct (side_of x Hx) as [Ix|Ix].
          * rewrite conn_cross_lr in C by assumption. discriminate.
          * exists x. split; [apply filter_In; auto|]. now rewrite <- (conn_in_r _ _ _ L). }
      simpl. now rewrite E1, E2.
    + (* disjunction: the clique lies on one side *)
      assert (Kne : exists x0, In x0 K).
      { destruct K as [|x0 K']; [|exists x0; now left].
        exfalso. pose proof (atoms_nonempty f1) as Ne.
        destruct (atoms f1) as [|n l] eqn:Ef; [contradiction|].
        destruct (Hm n) as [x [Hx _]].
        - simpl. apply in_or_app. left. rewrite Ef. now left.
        - intros [].
        - destruct Hx. }
      destruct Kne as [x0 Hx0].
      destruct (side_of x0 Hx0) as [I0|I0].
      * assert (Kin : forall x, In x K -> inb x (atoms f1) = true).
        { intros x Hx. destruct (side_of x Hx) as [Ix|Ix]; [assumption|].
          destruct (Nat.eq_dec x0 x) as [->|Ne]; [now rewrite (D x I0) in Ix|].
          specialize (Hc x0 x Hx0 Hx Ne). rewrite conn_cross_lr in Hc by assumption. discriminate. }
        assert (E1 : eval s f1 = true).
        { apply (IH1 K); auto.
          - intros x Hx. apply inb_In. auto.
          - intros x y Hx Hy Hxy. rewrite <- (conn_in_l _ _ _ L) by auto. auto.
          - intros y Hy HyK. assert (Iy : inb y (atoms f1) = true) by now apply inb_In.
            destruct (Hm y (in_or_app _ _ _ (or_introl Hy)) HyK) as [x [Hx C]].
            exists x. split; [assumption|]. rewrite <- (conn_in_l _ _ _ L) by auto. assumption. }
        simpl. now rewrite E1.
      * assert (Kin : forall x, In x K -> inb x (atoms f2) = true).
        { intros x Hx. destruct (side_of x Hx) as [Ix|Ix]; [|assumption].
          destruct (Nat.eq_dec x0 x) as [->|Ne]; [now rewrite (D x Ix) in I0|].
          specialize (Hc x0 x Hx0 Hx Ne). rewrite conn_cross_rl in Hc by assumption. discriminate. }
        assert (E2 : eval s f2 = true).
        { apply (IH2 K); auto.
          - intros x Hx. apply inb_In. auto.
          - intros x y Hx Hy Hxy. rewrite <- (conn_in_r _ _ _ L) by auto. auto.
          - intros y Hy HyK. assert (Iy : inb y (atoms f2) = true) by now apply inb_In.
            destruct (Hm y (in_or_app _ _ _ (or_intror Hy)) HyK) as [x [Hx C]].
            exists x. split; [assumption|]. rewrite <- (conn_in_r _ _ _ L) by auto. assumption. }
        simpl. rewrite E2. apply orb_true_r.
Qed.

(** The redex of a medial step and its effect on the web. *)

Ltac c5 Hcase v :=
  let A1 := fresh "A" in let A2 := fresh "A" in let A3 := fresh "A" in let A4 := fresh "A" in
  destruct (Hcase v) as [[A1 [A2 [A3 A4]]]|[[A1 [A2 [A3 A4]]]|[[A1 [A2 [A3 A4]]]|[[A1 [A2 [A3 A4]]]|[A1 [A2 [A3 A4]]]]]]];
  rewrite ?A1, ?A2, ?A3, ?A4 in *; simpl in *; try discriminate.

Lemma top_rm a b c d :
  linear (O (A a b) (A c d)) ->
  shape_m (conn (O (A a b) (A c d))) (atoms (O (A a b) (A c d)))
          (atoms a) (atoms b) (atoms c) (atoms d) /\
  effect (O (A a b) (A c d)) (A (O a c) (O b d))
         (fun x y => cross (atoms a) (atoms d) x y || cross (atoms b) (atoms c) x y) (Some true).
Proof.
  intro L. pose proof L as L0. unfold linear in L0. simpl in L0.
  destruct (NoDup_app_disj _ _ L0) as [Lab [Lcd D0]].
  destruct (NoDup_app_disj _ _ Lab) as [_ [_ Dab]].
  destruct (NoDup_app_disj _ _ Lcd) as [_ [_ Dcd]].
  assert (Dac : disj (atoms a) (atoms c)) by (intros z Z1 Z2; apply (D0 z); apply in_or_app; auto).
  assert (Dad : disj (atoms a) (atoms d)) by (intros z Z1 Z2; apply (D0 z); apply in_or_app; auto).
  assert (Dbc : disj (atoms b) (atoms c)) by (intros z Z1 Z2; apply (D0 z); apply in_or_app; auto).
  assert (Dbd : disj (atoms b) (atoms d)) by (intros z Z1 Z2; apply (D0 z); apply in_or_app; auto).
  assert (Hcase : forall z,
    (inb z (atoms a) = true /\ inb z (atoms b) = false /\ inb z (atoms c) = false /\ inb z (atoms d) = false) \/
    (inb z (atoms a) = false /\ inb z (atoms b) = true /\ inb z (atoms c) = false /\ inb z (atoms d) = false) \/
    (inb z (atoms a) = false /\ inb z (atoms b) = false /\ inb z (atoms c) = true /\ inb z (atoms d) = false) \/
    (inb z (atoms a) = false /\ inb z (atoms b) = false /\ inb z (atoms c) = false /\ inb z (atoms d) = true) \/
    (inb z (atoms a) = false /\ inb z (atoms b) = false /\ inb z (atoms c) = false /\ inb z (atoms d) = false)).
  { intro z. destruct (inb z (atoms a)) eqn:F; destruct (inb z (atoms b)) eqn:G;
      destruct (inb z (atoms c)) eqn:H; destruct (inb z (atoms d)) eqn:J; auto 12; exfalso;
      unfold disj in *; repeat match goal with Hb : inb _ _ = true |- _ => apply inb_In in Hb end; eauto. }
  split; [split|].
  - repeat split; apply atoms_nonempty.
  - split; [|split; [|split]]; intros z Z; simpl; apply in_or_app.
    + left; apply in_or_app; now left.
    + left; apply in_or_app; now right.
    + right; apply in_or_app; now left.
    + right; apply in_or_app; now right.
  - repeat split; assumption.
  - repeat split; intros x y Hx Hy; rewrite <- inb_In in Hx, Hy; rewrite ?inb_app in Hx, Hy;
      simpl; rewrite ?inb_app; c5 Hcase x; c5 Hcase y; reflexivity.
  - repeat split; intros z y y' Hz HzS Hy Hy';
      rewrite <- inb_In in Hz, Hy, Hy'; rewrite <- inb_false in HzS;
      simpl in Hz; rewrite ?inb_app in Hz, HzS, Hy, Hy';
      simpl; rewrite ?inb_app; c5 Hcase z; c5 Hcase y; c5 Hcase y'; reflexivity.
  - intros x y. unfold cross. simpl. rewrite ?inb_app. c5 Hcase x; c5 Hcase y; reflexivity.
Qed.

Lemma ctx_rm_spec f g :
  ctx rm f g -> linear f ->
  exists la lb lc ld, shape_m (conn f) (atoms f) la lb lc ld /\
    effect f g (fun x y => cross la ld x y || cross lb lc x y) (Some true).
Proof.
  assert (Ein : forall la lb lc ld U, incl la U -> incl lb U -> incl lc U -> incl ld U ->
            forall x y, cross la ld x y || cross lb lc x y = true -> inb x U = true /\ inb y U = true).
  { intros la lb lc ld U Ha Hb Hc Hd x y H. apply orb_true_iff in H as [H|H];
      [apply (cross_in la ld U)|apply (cross_in lb lc U)]; assumption. }
  induction 1 as [f g H|b f f' h H IH|b f f' h H IH]; intro L.
  - destruct H as [a b c d]. exists (atoms a), (atoms b), (atoms c), (atoms d). now apply top_rm.
  - destruct (linear_N _ _ _ L) as [Lf _].
    destruct (IH Lf) as [la [lb [lc [ld [[Ne [Sa [Sb [Sc Sd]]] Dj [E1 [E2 E3]] [M1 [M2 [M3 [M4 [M5 [M6 M7]]]]]]] Ef]]]]].
    exists la, lb, lc, ld. split; [split|].
    + exact Ne.
    + repeat split; eapply incl_tran; eauto using incl_atoms_l.
    + exact Dj.
    + repeat split; apply all_v_lift_l; auto using incl_app.
    + repeat split; apply module_lift_l; auto using incl_app, incl_app3.
    + apply effect_lift_l; auto.
      * exact (ctx_atoms _ _ _ rm_atoms H).
      * eauto.
  - destruct (linear_N _ _ _ L) as [_ [Lf _]].
    destruct (IH Lf) as [la [lb [lc [ld [[Ne [Sa [Sb [Sc Sd]]] Dj [E1 [E2 E3]] [M1 [M2 [M3 [M4 [M5 [M6 M7]]]]]]] Ef]]]]].
    exists la, lb, lc, ld. split; [split|].
    + exact Ne.
    + repeat split; eapply incl_tran; eauto using incl_atoms_r.
    + exact Dj.
    + repeat split; apply all_v_lift_r; auto using incl_app.
    + repeat split; apply module_lift_r; auto using incl_app, incl_app3.
    + apply effect_lift_r; auto.
      * exact (ctx_atoms _ _ _ rm_atoms H).
      * eauto.
Qed.
