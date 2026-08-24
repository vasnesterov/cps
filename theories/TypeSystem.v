(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import Arith.
Require Import Relations.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.Syntax.
Require Import Local.Context.
Require Import Local.Metatheory.
Require Import Local.Equational.
Require Import Local.Reduction.
Require Import Local.Observational.

Import ListNotations.

(** ** Type system *)

Definition env: Set :=
  list pseudoterm.

Inductive simple: pseudoterm -> Prop :=
  | simple_base:
    simple base
  | simple_negation:
    forall ts,
    Forall simple ts -> simple (negation ts).

Notation valid_env g :=
  (Forall simple g).

(* We are free to take a simpler definition here since we're only dealing with
   simple types. Reasoning about dependent types will require much more care! *)

Inductive typing: env -> relation pseudoterm :=
  | typing_bound:
    forall g n t,
    valid_env g ->
    item t g n ->
    typing g n t
  | typing_jump:
    forall g k xs ts,
    typing g k (negation ts) ->
    Forall2 (typing g) xs ts ->
    typing g (jump k xs) void
  | typing_bind:
    forall g b ts c,
    typing (negation ts :: g) b void ->
    typing (ts ++ g) c void ->
    typing g (bind b ts c) void.

Global Hint Constructors typing: cps.

Local Goal
  let G := [base; base; base; negation [base; base]] in
  typing G ex1 void.
Proof.
  compute.
  repeat econstructor.
Qed.

Local Goal
  let G := [base; base; base; negation [base; base]] in
  typing G ex2 void.
Proof.
  compute.
  repeat econstructor.
Qed.

Local Goal
  let G := [base; base; base; negation [base; base]] in
  typing G ex3 void.
Proof.
  compute.
  repeat econstructor.
Qed.

Lemma valid_env_typing:
  forall g e t,
  typing g e t ->
  valid_env g.
Proof.
  induction 1.
  - assumption.
  - assumption.
  - dependent destruction IHtyping1.
    assumption.
Qed.

Lemma typing_bound_is_simple:
  forall g n t,
  typing g (bound n) t ->
  simple t.
Proof.
  intros.
  dependent destruction H.
  replace t with (nth n g void).
  - apply Forall_nth.
    + assumption.
    + apply item_valid_index with t.
      assumption.
  - apply nth_item.
    assumption.
Qed.

Lemma typing_bound_cant_be_void:
  forall g n,
  ~typing g (bound n) void.
Proof.
  intros g n ?.
  apply typing_bound_is_simple in H.
  inversion H.
Qed.

Lemma simple_types_ignore_substitution:
  forall t,
  simple t ->
  forall s,
  inst s t = t.
Proof.
  induction t using pseudoterm_deepind; intros.
  - inversion H.
  - dependent destruction H0.
    + reflexivity.
    + sigma; f_equal.
      induction H; auto.
      dependent destruction H0.
      simpl; f_equal.
      * sigma; auto.
      * auto.
  - exfalso.
    inversion H0.
  - exfalso.
    inversion H0.
Qed.

Lemma simple_env_ignores_lift:
  forall ts,
  valid_env ts ->
  forall i k,
  traverse_list (lift i) k ts = ts.
Proof.
  induction 1; simpl; intros.
  - reflexivity.
  - f_equal; auto.
    rewrite traverse_list_length.
    sigma.
    now apply simple_types_ignore_substitution.
Qed.

Lemma simple_env_ignores_subst:
  forall ts,
  valid_env ts ->
  forall y k,
  traverse_list (subst y) k ts = ts.
Proof.
  induction 1; simpl; intros.
  - reflexivity.
  - f_equal; auto.
    rewrite traverse_list_length.
    sigma.
    now apply simple_types_ignore_substitution.
Qed.

Lemma simple_types_are_closed:
  forall t,
  simple t ->
  forall k,
  not_free k t.
Proof.
  induction t using pseudoterm_deepind; intros.
  - exfalso.
    inversion H.
  - dependent destruction H0.
    + clear H.
      repeat constructor.
    + constructor.
      generalize dependent k.
      induction ts; intros.
      * constructor.
      * dependent destruction H.
        dependent destruction H1.
        constructor; auto.
  - exfalso.
    inversion H0.
  - exfalso.
    inversion H0.
Qed.

Lemma not_free_list_negation:
  forall ts,
  valid_env ts ->
  forall k,
  not_free_list NEGATION k ts.
Proof.
  intros.
  enough (not_free k (negation ts)).
  - dependent destruction H0.
    assumption.
  - apply simple_types_are_closed.
    now constructor. 
Qed.

Lemma not_free_typing:
  forall b g t,
  typing g b t ->
  forall k,
  k >= length g ->
  not_free k b.
Proof.
  induction b using pseudoterm_deepind; intros.
  - dependent destruction H.
    apply item_valid_index in H0.
    constructor.
    lia.
  - inversion H0.
  - dependent destruction H0.
    constructor.
    + eapply IHb; eauto.
    + clear H0 IHb.
      generalize dependent ts.
      induction H; intros.
      * constructor.
      * dependent destruction H1.
        constructor; eauto.
  - dependent destruction H0.
    constructor.
    + eapply IHb1; eauto.
      simpl; lia.
    + apply valid_env_typing in H0_.
      dependent destruction H0_.
      dependent destruction H0.
      clear H IHb1 IHb2 H0_ H0_0 H1 b1 b2 g.
      (* Of course, simple types never have free variables! *)
      now apply not_free_list_negation.
    + eapply IHb2; eauto.
      rewrite app_length; lia.
Qed.

(* -------------------------------------------------------------------------- *)

Section Structural.

  Variable R: env -> pseudoterm -> Prop.

  Definition WEAKENING: Prop :=
    forall g c,
    R g c ->
    forall t,
    simple t ->
    R (t :: g) (lift 1 0 c).

  Definition EXCHANGE: Prop :=
    forall g c,
    R g c ->
    forall n h,
    switch n g h ->
    R h (switch_bindings n c).

  Definition CONTRACTION: Prop :=
    forall g c t,
    R (t :: t :: g) c ->
    R (t :: g) (subst (bound 0) 0 c).

End Structural.

(* -------------------------------------------------------------------------- *)

Lemma valid_env_insert:
  forall ts,
  Forall simple ts ->
  forall n g h,
  insert ts n g h ->
  valid_env g <-> valid_env h.
Proof.
  induction 2; split; intros.
  - apply Forall_app.
    now split.
  - clear H.
    induction ts; simpl in H0.
    + assumption.
    + dependent destruction H0.
      now apply IHts.
  - dependent destruction H1.
    constructor.
    + assumption.
    + now apply IHinsert.
  - dependent destruction H1.
    constructor.
    + assumption.
    + now apply IHinsert.
Qed.

Local Hint Resolve -> valid_env_insert: cps.

Lemma typing_lift:
  forall e g t,
  typing g e t ->
  forall us k,
  valid_env us ->
  forall h,
  insert us k g h ->
  typing h (lift (length us) k e) t.
Proof.
  induction e using pseudoterm_deepind; intros.
  - dependent destruction H.
    destruct (le_gt_dec k n).
    + rewrite lift_bound_ge; try lia.
      constructor; eauto with cps.
      eapply item_insert_ge; eauto.
    + rewrite lift_bound_lt; try lia.
      constructor; eauto with cps.
      eapply item_insert_lt; eauto.
  - inversion H0.
  - dependent destruction H0.
    rewrite lift_distributes_over_jump.
    econstructor.
    + eapply IHe; eauto.
    + clear IHe H0.
      generalize dependent ts.
      induction xs; intros.
      * simpl in H, H1 |- *.
        dependent destruction H1.
        constructor.
      * simpl in H, H1 |- *.
        dependent destruction H.
        dependent destruction H1.
        constructor; eauto.
  - dependent destruction H0.
    rewrite lift_distributes_over_bind.
    constructor.
    + replace (negation (traverse_list (lift (length us)) k ts)) with
        (negation ts).
      * eapply IHe1; eauto.
        now constructor.
      * f_equal.
        apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        now rewrite simple_env_ignores_lift.
    + replace (traverse_list (lift (length us)) k ts) with ts.
      * eapply IHe2; eauto.
        rewrite Nat.add_comm.
        now apply insert_app.
      * apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        now rewrite simple_env_ignores_lift.
Qed.

Theorem weakening:
  WEAKENING (fun g c => typing g c void).
Proof.
  intros g c ? t ?.
  replace 1 with (length [t]) by auto.
  apply typing_lift with g.
  - assumption.
  - auto.
  - constructor.
Qed.

(* -------------------------------------------------------------------------- *)

Lemma valid_env_switch_bindings:
  forall n g h,
  switch n g h ->
  valid_env g <-> valid_env h.
Proof.
  induction 1; split; intros.
  - dependent destruction H.
    dependent destruction H0.
    firstorder.
  - dependent destruction H.
    dependent destruction H0.
    firstorder.
  - dependent destruction H0.
    firstorder.
  - dependent destruction H0.
    firstorder.
Qed.

Local Hint Resolve -> valid_env_switch_bindings: cps.

Lemma item_switch_gt:
  forall {T} m g h,
  @switch T m g h ->
  forall k y,
  m > k ->
  @item T y g k ->
  @item T y h k.
Proof.
  induction 1; intros k y Hm Hi.
  - exfalso; lia.
  - destruct k.
    + dependent destruction Hi.
      constructor.
    + dependent destruction Hi.
      constructor.
      apply IHswitch; auto.
      lia.
Qed.

Lemma item_switch_eq1:
  forall {T} m g h,
  @switch T m g h ->
  forall y,
  @item T y g m ->
  @item T y h (S m).
Proof.
  induction 1; intros y Hi.
  - dependent destruction Hi.
    constructor.
    constructor.
  - dependent destruction Hi.
    constructor.
    apply IHswitch; auto.
Qed.

Lemma item_switch_eq2:
  forall {T} m g h,
  @switch T m g h ->
  forall y,
  @item T y g (S m) ->
  @item T y h m.
Proof.
  induction 1; intros y Hi.
  - dependent destruction Hi.
    dependent destruction Hi.
    constructor.
  - dependent destruction Hi.
    constructor.
    apply IHswitch; auto.
Qed.

Lemma item_switch_lt:
  forall {T} m g h,
  @switch T m g h ->
  forall k y,
  S m < k ->
  @item T y g k ->
  @item T y h k.
Proof.
  induction 1; intros k y Hm Hi.
  - destruct k as [ | [ | k ] ]; try lia.
    dependent destruction Hi.
    dependent destruction Hi.
    constructor.
    constructor.
    assumption.
  - destruct k; try lia.
    dependent destruction Hi.
    constructor.
    apply IHswitch; auto.
    lia.
Qed.

Lemma simple_env_ignores_switch_bindings:
  forall ts,
  valid_env ts ->
  forall k,
  traverse_list switch_bindings k ts = ts.
Proof.
  induction 1; simpl; intros.
  - reflexivity.
  - f_equal; auto.
    rewrite traverse_list_length.
    sigma.
    now apply simple_types_ignore_substitution.
Qed.

Lemma typing_switch_bindings:
  forall e g t,
  typing g e t ->
  forall n h,
  switch n g h ->
  typing h (switch_bindings n e) t.
Proof.
  induction e using pseudoterm_deepind; intros.
  - rename n0 into m.
    dependent destruction H.
    (* TODO: there's gotta be a better way... *)
    assert ((m > n) \/ (m = n) \/ (S m = n) \/ (S m < n))
      as [ ? | [ ? | [ ? | ? ] ] ] by lia.
    + unfold switch_bindings.
      sigma.
      constructor; eauto with cps.
      eapply item_switch_gt; eauto.
    + dependent destruction H2.
      unfold switch_bindings.
      sigma.
      constructor; eauto with cps.
      eapply item_switch_eq1; eauto.
    + dependent destruction H2.
      unfold switch_bindings.
      sigma.
      constructor; eauto with cps.
      eapply item_switch_eq2; eauto.
    + unfold switch_bindings.
      sigma.
      replace (S (S (m + n)) - m - 2) with n by lia.
      constructor; eauto with cps.
      eapply item_switch_lt; eauto.
  - inversion H0.
  - dependent destruction H0.
    rewrite switch_bindings_distributes_over_jump.
    econstructor.
    + apply IHe with g; eauto.
    + clear IHe H0.
      generalize dependent ts.
      induction xs; intros.
      * simpl in H, H1 |- *.
        dependent destruction H1.
        constructor.
      * simpl in H, H1 |- *.
        dependent destruction H.
        dependent destruction H1.
        constructor; eauto.
  - dependent destruction H0.
    rewrite switch_bindings_distributes_over_bind.
    constructor.
    + apply IHe1 with (negation ts :: g); eauto.
      replace (negation (traverse_list switch_bindings n ts))
        with (negation ts).
      * constructor.
        assumption.
      * f_equal.
        apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        (* From H0. *)
        now rewrite simple_env_ignores_switch_bindings.
    + apply IHe2 with (ts ++ g); eauto.
      rewrite Nat.add_comm.
      replace (traverse_list switch_bindings n ts) with ts.
      * apply switch_app.
        assumption.
      * apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        (* From H0. *)
        now rewrite simple_env_ignores_switch_bindings.
Qed.

Theorem exchange:
  EXCHANGE (fun g c => typing g c void).
Proof.
  intros g c ? n h ?.
  apply typing_switch_bindings with g.
  - assumption.
  - assumption.
Qed.

(* -------------------------------------------------------------------------- *)

Lemma valid_env_join:
  forall n g h,
  join n g h ->
  valid_env g <-> valid_env h.
Proof.
  induction 1; split; intros.
  - dependent destruction H.
    assumption.
  - dependent destruction H.
    firstorder.
  - dependent destruction H0.
    firstorder.
  - dependent destruction H0.
    firstorder.
Qed.

Local Hint Resolve -> valid_env_join: cps.

Lemma item_join_gt:
  forall {T} m g h,
  @join T m g h ->
  forall k y,
  m < k ->
  @item T y g k ->
  @item T y h (pred k).
Proof.
  induction 1; intros k y Hm Hi.
  - destruct k; try lia.
    dependent destruction Hi.
    now simpl.
  - destruct k as [ | [ | k ] ]; try lia.
    dependent destruction Hi.
    simpl.
    constructor.
    apply (IHjoin (S k)); auto.
    lia.
Qed.

Lemma item_join_eq:
  forall {T} m g h,
  @join T m g h ->
  forall y,
  @item T y g m ->
  @item T y h m.
Proof.
  induction 1; intros y Hi.
  - dependent destruction Hi.
    constructor.
  - dependent destruction Hi.
    constructor.
    apply IHjoin; auto.
Qed.

Lemma item_join_lt:
  forall {T} m g h,
  @join T m g h ->
  forall k y,
  k < m ->
  @item T y g k ->
  @item T y h k.
Proof.
  induction 1; intros k y Hm Hi.
  - exfalso; lia.
  - destruct k.
    + dependent destruction Hi.
      constructor.
    + dependent destruction Hi.
      constructor.
      apply IHjoin; auto.
      lia.
Qed.

Lemma typing_subst0:
  forall e g t,
  typing g e t ->
  forall n h,
  join n g h ->
  typing h (subst (bound 0) n e) t.
Proof.
  induction e using pseudoterm_deepind; intros.
  - rename n0 into m.
    dependent destruction H.
    destruct (lt_eq_lt_dec m n) as [ [ ? | ? ] | ? ].
    + rewrite subst_bound_gt; try lia.
      constructor; eauto with cps.
      eapply item_join_gt; eauto.
    + dependent destruction e.
      rewrite subst_bound_eq; try lia.
      rewrite lift_bound_ge; try lia.
      replace (m + 0) with m; try lia.
      constructor; eauto with cps.
      eapply item_join_eq; eauto.
    + rewrite subst_bound_lt; try lia.
      constructor; eauto with cps.
      eapply item_join_lt; eauto.
  - inversion H0.
  - dependent destruction H0.
    rewrite subst_distributes_over_jump.
    econstructor.
    + apply IHe with g; eauto.
    + clear IHe H0.
      generalize dependent ts.
      induction xs; intros.
      * simpl in H, H1 |- *.
        dependent destruction H1.
        constructor.
      * simpl in H, H1 |- *.
        dependent destruction H.
        dependent destruction H1.
        constructor; eauto.
  - dependent destruction H0.
    rewrite subst_distributes_over_bind.
    constructor.
    + apply IHe1 with (negation ts :: g); eauto.
      replace (negation (traverse_list (subst (bound 0)) n ts)) with
        (negation ts).
      * constructor.
        assumption.
      * f_equal.
        apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        now rewrite simple_env_ignores_subst.
    + apply IHe2 with (ts ++ g); eauto.
      rewrite Nat.add_comm.
      replace (traverse_list (subst (bound 0)) n ts) with ts.
      * apply join_app.
        assumption.
      * apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        now rewrite simple_env_ignores_subst.
Qed.

Theorem contraction:
  CONTRACTION (fun g c => typing g c void).
Proof.
  intros g c t ?.
  apply typing_subst0 with (t :: t :: g).
  - assumption.
  - constructor.
Qed.

(* -------------------------------------------------------------------------- *)

Lemma typing_implies_correct_arity:
  forall (h: context) ts g xs,
  typing (negation ts :: g) (h (jump #h xs)) void ->
  length xs = length ts.
Proof.
  (* Of course we have to generalize our induction a bit. *)
  assert (forall (h: context) n ts g xs,
    item (negation ts) g n ->
    typing g (h (jump (n + #h) xs)) void ->
    length xs = length ts).
  - induction h; simpl; intros.
    + rewrite Nat.add_comm in H0; simpl in H0.
      dependent destruction H0.
      dependent destruction H0.
      rename ts0 into us.
      assert (negation ts = negation us).
      * eapply item_unique; eauto.
      * dependent destruction H3; clear H1.
        apply Forall2_length in H2.
        assumption.
    + rename ts0 into us.
      dependent destruction H0.
      apply IHh with (S n) (negation ts :: g).
      * auto with cps.
      * replace (S n + #h) with (n + S #h); try lia.
        assumption.
    + rename ts0 into us.
      dependent destruction H0.
      apply IHh with (length ts + n) (ts ++ g).
      * rewrite Nat.add_comm.
        apply item_insert_head.
        assumption.
      * replace (length ts + n + #h) with (n + (#h + length ts)); try lia.
        assumption.
  (* There we go, now we can show it. *)
  - intros.
    eapply H with (g := negation ts :: g) (n := 0).
    + constructor.
    + eassumption.
Qed.

Theorem progress:
  forall g b,
  typing g b void ->
  (exists k, converges b k) \/ (exists c, head b c).
Proof.
  intros.
  dependent induction H.
  - exfalso.
    eapply typing_bound_cant_be_void with g n.
    constructor; auto.
  - clear IHtyping.
    dependent destruction H.
    left; exists n.
    constructor.
  - clear IHtyping2.
    destruct IHtyping1 as [ (k, ?) | (d, ?) ]; auto.
    + destruct k.
      * dependent destruction H1 using converges_inv; simpl.
        right; eexists.
        apply head_longjmp with (r := context_hole); auto with cps.
        eapply typing_implies_correct_arity; eauto.
      * left; exists k.
        constructor; auto.
    + right; eexists.
      apply head_bind_left; eauto.
Qed.

(* -------------------------------------------------------------------------- *)

Lemma valid_env_drop:
  forall k n g h,
  drop k n g h ->
  valid_env g -> valid_env h.
Proof.
  induction 1; intros.
  - assumption.
  - dependent destruction H0.
    firstorder.
  - dependent destruction H0.
    firstorder.
Qed.

Local Hint Resolve valid_env_drop: cps.

Lemma item_drop_gt:
  forall {T} a b g h,
  @drop T a b g h ->
  b = 1 ->
  forall p z,
  a < p ->
  @item T z g p ->
  @item T z h (pred p).
Proof.
  induction 1; intros Hb p z Hp Hz.
  - discriminate.
  - dependent destruction Hb.
    dependent destruction H.
    destruct p; try lia.
    dependent destruction Hz.
    now simpl.
  - destruct p as [ | [ | p ] ]; try lia.
    dependent destruction Hz.
    simpl.
    constructor.
    apply (IHdrop Hb (S p)); auto.
    lia.
Qed.

Lemma item_drop_lt:
  forall {T} a b g h,
  @drop T a b g h ->
  forall p z,
  p < a ->
  @item T z g p ->
  @item T z h p.
Proof.
  induction 1; intros p z Hp Hz.
  - exfalso; lia.
  - exfalso; lia.
  - destruct p.
    + dependent destruction Hz.
      constructor.
    + dependent destruction Hz.
      constructor.
      apply IHdrop; auto.
      lia.
Qed.

Lemma typing_remove_binding:
  forall e g t,
  typing g e t ->
  forall k h,
  drop k 1 g h ->
  not_free k e ->
  typing h (remove_binding k e) t.
Proof.
  induction e using pseudoterm_deepind; intros.
  - dependent destruction H.
    unfold remove_binding.
    destruct (lt_eq_lt_dec k n) as [ [ ? | ? ] | ? ].
    + rewrite subst_bound_gt; try lia.
      constructor; eauto with cps.
      eapply item_drop_gt; eauto.
    + exfalso.
      dependent destruction H2.
      contradiction.
    + rewrite subst_bound_lt; try lia.
      constructor; eauto with cps.
      eapply item_drop_lt; eauto.
  - inversion H0.
  - unfold remove_binding.
    dependent destruction H0.
    dependent destruction H3.
    rewrite subst_distributes_over_jump.
    econstructor.
    + apply IHe with g; eauto.
    + clear IHe H0 H3.
      generalize dependent ts.
      induction xs; intros.
      * simpl in H, H1, H4 |- *.
        dependent destruction H1.
        constructor.
      * simpl in H, H1, H4 |- *.
        dependent destruction H.
        dependent destruction H1.
        dependent destruction H4.
        constructor; eauto.
  - unfold remove_binding.
    dependent destruction H0.
    rewrite subst_distributes_over_bind.
    constructor.
    + apply IHe1 with (negation ts :: g); eauto.
      replace (negation (traverse_list (subst (bound 0)) k ts)) with
        (negation ts).
      * constructor.
        assumption.
      * f_equal.
        apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        now rewrite simple_env_ignores_subst.
      * dependent destruction H2.
        assumption.
    + apply IHe2 with (ts ++ g); eauto.
      rewrite Nat.add_comm.
      replace (traverse_list (subst (bound 0)) k ts) with ts.
      * apply drop_app.
        assumption.
      * apply valid_env_typing in H0_.
        dependent destruction H0_.
        dependent destruction H0.
        now rewrite simple_env_ignores_subst.
      * dependent destruction H2.
        rewrite Nat.add_comm.
        assumption.
Qed.

Lemma typing_smol:
  forall b c,
  smol b c ->
  forall g,
  typing g b void ->
  typing g c void.
Proof.
  induction 1; intros.
  - dependent destruction H0.
    eapply typing_remove_binding.
    + eassumption.
    + repeat constructor.
    + assumption.
  - dependent destruction H0.
    constructor; auto.
  - dependent destruction H0.
    constructor; auto.
Qed.

Lemma valid_env_remove:
  forall us t g,
  valid_env (us ++ t :: g) ->
  valid_env (us ++ g).
Proof.
  intros.
  apply Forall_app in H as (?, ?).
  dependent destruction H0.
  now apply Forall_app.
Qed.

Lemma typing_subst:
  forall e us t g y t0,
  typing g y t ->
  typing (us ++ t :: g) e t0 ->
  typing (us ++ g) (subst y (length us) e) t0.
Proof.
  induction e using pseudoterm_deepind; intros.
  - rename n into m.
    dependent destruction H0.
    destruct (lt_eq_lt_dec m (length us)) as [ [ ? | ? ] | ? ].
    + rewrite subst_bound_lt; try lia.
      constructor.
      * now apply valid_env_remove with t.
      * apply item_insert_tail.
        apply item_ignore_tail with (ys := t :: g); auto.
    + rewrite subst_bound_eq; auto.
      apply item_ignore_head in H1; try lia.
      rewrite e in H1.
      rewrite Nat.sub_diag in H1.
      dependent destruction H1.
      rewrite e.
      apply typing_lift with g; auto.
      * apply Forall_app in H0 as (?, ?); auto.
      * constructor.
    + rewrite subst_bound_gt; try lia.
      constructor.
      * now apply valid_env_remove with t.
      * apply item_ignore_head in H1; try lia.
        destruct (m - length us) as [ | k ] eqn:?; try lia.
        dependent destruction H1.
        replace (pred m) with (k + length us) by lia.
        now apply item_insert_head.
  - inversion H1.
  - dependent destruction H1.
    rewrite subst_distributes_over_jump.
    econstructor.
    + apply IHe with t; eauto.
    + clear IHe H1.
      generalize dependent ts.
      induction xs; intros.
      * simpl in H, H2 |- *.
        dependent destruction H2.
        constructor.
      * simpl in H, H2 |- *.
        dependent destruction H.
        dependent destruction H2.
        constructor; eauto.
  - dependent destruction H1.
    assert (valid_env ts) as Hts.
    { apply valid_env_typing in H1_0.
      apply Forall_app in H1_0 as (?, ?).
      assumption. }
    rewrite subst_distributes_over_bind.
    rewrite simple_env_ignores_subst; auto.
    constructor.
    + replace (S (length us)) with (length (negation ts :: us)) by auto.
      replace (negation ts :: us ++ g) with ((negation ts :: us) ++ g) by auto.
      apply IHe1 with t; auto.
    + replace (length us + length ts) with (length (ts ++ us)) by
        (rewrite app_length; lia).
      replace (ts ++ us ++ g) with ((ts ++ us) ++ g) by (now rewrite app_assoc).
      apply IHe2 with t; auto.
      now rewrite <- app_assoc.
Qed.

Lemma typing_apply_parameters:
  forall xs ts g,
  Forall2 (typing g) xs ts ->
  valid_env ts ->
  forall us e,
  valid_env us ->
  typing (us ++ ts ++ g) e void ->
  typing (us ++ g) (apply_parameters xs (length us) e) void.
Proof.
  induction 1; intros.
  - simpl in H1 |- *.
    unfold apply_parameters.
    sigma.
    assumption.
  - rewrite apply_parameters_cons.
    dependent destruction H1.
    apply typing_subst with (t := y); auto.
    replace (1 + length us) with (length (us ++ [y])) by
      (rewrite app_length; simpl; lia).
    replace (us ++ y :: g) with ((us ++ [y]) ++ g) by (now rewrite <- app_assoc).
    apply IHForall2; auto.
    + apply Forall_app; split; auto.
    + rewrite <- app_assoc.
      simpl.
      assumption.
Qed.

Lemma typing_context_split:
  forall (h: context) g e,
  typing g (h e) void ->
  exists us,
  length us = #h /\ valid_env us /\ typing (us ++ g) e void /\
    (forall f, typing (us ++ g) f void -> typing g (h f) void).
Proof.
  induction h; intros.
  - exists (@nil pseudoterm).
    simpl.
    repeat split; auto.
  - simpl in H |- *.
    dependent destruction H.
    destruct IHh with (negation ts :: g) e as (us, (?, (?, (?, ?)))); auto.
    exists (us ++ [negation ts]).
    repeat split.
    + rewrite app_length; simpl; lia.
    + apply Forall_app; split; auto.
      constructor; auto.
      apply valid_env_typing in H.
      now dependent destruction H.
    + now rewrite <- app_assoc.
    + intros f Hf.
      constructor; auto.
      apply H4.
      now rewrite <- app_assoc in Hf.
  - simpl in H |- *.
    dependent destruction H.
    destruct IHh with (ts ++ g) e as (us, (?, (?, (?, ?)))); auto.
    exists (us ++ ts).
    repeat split.
    + rewrite app_length; lia.
    + apply Forall_app; split; auto.
      apply valid_env_typing in H0.
      now apply Forall_app in H0 as (?, ?).
    + now rewrite <- app_assoc.
    + intros f Hf.
      constructor; auto.
      apply H4.
      now rewrite <- app_assoc in Hf.
Qed.

Lemma typing_beta:
  forall b c,
  beta b c ->
  forall g,
  typing g b void ->
  typing g c void.
Proof.
  induction 1; intros.
  - dependent destruction H0.
    constructor; auto.
    (* Hmmm... *)
    destruct typing_context_split with h (negation ts :: g) (jump #h xs) as
      (us, (Hlen, (Hus, (Hjmp, Hrep)))); auto.
    apply Hrep.
    dependent destruction Hjmp.
    dependent destruction Hjmp.
    apply item_ignore_head in H1; try lia.
    rewrite Hlen in H1.
    rewrite Nat.sub_diag in H1.
    dependent destruction H1.
    assert (valid_env ts) as Hts.
    { apply valid_env_typing in H0_0.
      now apply Forall_app in H0_0 as (?, ?). }
    apply typing_apply_parameters with (ts := ts) (g := us ++ negation ts :: g)
      (us := @nil pseudoterm); auto.
    simpl.
    replace (S #h) with (length (us ++ [negation ts])) by
      (rewrite app_length; simpl; lia).
    replace (ts ++ us ++ negation ts :: g) with (ts ++ (us ++ [negation ts]) ++ g)
      by (now rewrite <- app_assoc).
    apply typing_lift with (g := ts ++ g); auto.
    + apply Forall_app; split; auto.
      repeat constructor; auto.
    + replace (length ts) with (length ts + 0) by lia.
      apply insert_app.
      constructor.
  - dependent destruction H0.
    constructor; auto.
  - dependent destruction H0.
    constructor; auto.
Qed.

Theorem subject_reduction:
  forall b c,
  step b c ->
  forall g,
  typing g b void ->
  typing g c void.
Proof.
  intros.
  apply step_characterization in H.
  destruct H.
  - apply typing_beta with b; auto.
  - apply typing_smol with b; auto.
Qed.

(* -------------------------------------------------------------------------- *)

Example subject_expansion_failure:
  (* We do NOT have subject expansion! *)
  exists g b c,
  beta b c /\ typing g c void /\ ~typing g b void.
Proof.
  (*
    k: ~() |- j<j> { j<x> = k<> }   --->   k: ~() |- k<> { j<x> = k<> }
  *)
  exists [negation []].
  exists (bind (jump 0 [bound 0]) [base] (jump 1 [])).
  exists (bind (jump 1 []) [base] (jump 1 [])).
  repeat split.
  - apply beta_ctxjmp with (h := context_hole).
    reflexivity.
  - repeat econstructor.
  - intros ?.
    dependent destruction H.
    dependent destruction H.
    dependent destruction H.
    dependent destruction H0.
    dependent destruction H1.
    dependent destruction H0.
    dependent destruction H1.
Qed.
