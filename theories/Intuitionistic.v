(******************************************************************************)
(*   Copyright (c) 2019--2025 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import List.
Require Import Arith.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Syntax.
Require Import Local.Context.
Require Import Local.Reduction.

Import ListNotations.

Variant polarity: Set :=
  | cartesian
  | linear
  | consumed.

Definition consume: list polarity -> list polarity :=
  map (fun x =>
    match x with
    | cartesian => cartesian
    | linear => consumed
    | consumed => consumed
    end).

Inductive lift_var (P: nat -> Prop): pseudoterm -> Prop :=
  | lift_var_bound:
    forall n,
    P n ->
    lift_var P (bound n).

(* Generalized from Kennedy's paper; this judgement implies that a CPS-calculus
   term behaves without control effects (read: no call/cc). TODO: generalize
   functions for multiple returns and branching (i.e., allow for products and
   coproducts), also for continuations appearing at any position (for, e.g.,
   Fischer's translation). *)

Inductive intuitionistic: list polarity -> pseudoterm -> Prop :=
  (*
     k in D, xs in G
    -----------------
      G; D |- k<xs>
  *)
  | intuitionistic_ret:
    forall g k xs,
    item linear g k ->
    Forall (lift_var (item cartesian g)) xs ->
    intuitionistic g (jump k xs)
  (*
     k in D, x, ys in G
    --------------------
      G; D |- x<ys, k>
  *)
  | intuitionistic_app:
    forall g x k ys,
    item linear g k ->
    item cartesian g x ->
    Forall (lift_var (item cartesian g)) ys ->
    intuitionistic g (jump x (bound k :: ys))
  (*
     G; D, k |- b     G, ys; D |- c
    --------------------------------
        G; D |- b { k<ys> = c }
  *)
  | intuitionistic_con:
    forall g b ts c,
    intuitionistic (linear :: g) b ->
    intuitionistic (repeat cartesian (length ts) ++ g) c ->
    intuitionistic g (bind b ts c)
  (*
     G, x; D |- b     G, ys; k |- c
    --------------------------------
       G; D |- b { x<ys, k> = c }
  *)
  | intuitionistic_fun:
    forall g b ts u tsu c,
    tsu = ts ++ [u] ->
    intuitionistic (cartesian :: g) b ->
    intuitionistic (linear :: repeat cartesian (length ts) ++ consume g) c ->
    intuitionistic g (bind b tsu c).

Local Lemma polarity_eq_dec:
  forall p q: polarity,
  { p = q } + { p <> q }.
Proof.
  decide equality.
Qed.

Local Lemma item_polarity_is_dec:
  forall (g: list polarity) (p: polarity) (k: nat),
  { item p g k } + { ~item p g k }.
Proof.
  induction g; intros.
  - right; inversion 1.
  - destruct k as [ | k ].
    + destruct polarity_eq_dec with a p as [ ?H | ?H ].
      * left; subst; constructor.
      * right; intro.
        dependent destruction H0.
        now apply H.
    + destruct IHg with p k as [ ?H | ?H ].
      * left; now constructor.
      * right; intro.
        dependent destruction H0.
        now apply H.
Qed.

Local Lemma item_polarity_unique:
  forall (g: list polarity) (k: nat) (p q: polarity),
  item p g k ->
  item q g k ->
  p = q.
Proof.
  induction g; intros.
  - inversion H.
  - dependent destruction H; dependent destruction H0.
    + reflexivity.
    + now apply IHg with n.
Qed.

Local Lemma lift_var_list_is_dec:
  forall (g: list polarity) (xs: list pseudoterm),
  { Forall (lift_var (item cartesian g)) xs } +
  { ~Forall (lift_var (item cartesian g)) xs }.
Proof.
  induction xs.
  - left; constructor.
  - destruct a as [ n | x ys | f ys | b ss c ].
    + destruct item_polarity_is_dec with g cartesian n as [ H1 | H1 ].
      * destruct IHxs as [ H2 | H2 ].
        --- left; constructor.
            +++ now constructor.
            +++ assumption.
        --- right; intro Hf.
            apply Forall_inv_tail in Hf.
            contradiction.
      * right; intro Hf.
        apply Forall_inv in Hf.
        apply H1.
        now dependent destruction Hf.
    + right; intro Hf.
      apply Forall_inv in Hf.
      inversion Hf.
    + right; intro Hf.
      apply Forall_inv in Hf.
      inversion Hf.
    + right; intro Hf.
      apply Forall_inv in Hf.
      inversion Hf.
Qed.

Lemma intuitionistic_is_dec:
  forall b g,
  { intuitionistic g b } + { ~intuitionistic g b }.
Proof.
  induction b; intros.
  (* Case: bound. *)
  - right.
    inversion 1.
  (* Case: type. *)
  - right.
    inversion 1.
  (* Case: jump. *)
  - (* Skip invalid cases... *)
    destruct b; try now (right; inversion 1).
    (* Are we jumping to a continuation or to a function...? *)
    rename n into x.
    destruct item_polarity_is_dec with g cartesian x as [ H1 | H1 ].
    + (* The head is a cartesian variable, so this can't be a return; it may,
         however, be an application. *)
      destruct xs as [ | y ys ].
      * right; intro Hf.
        dependent destruction Hf.
        assert (cartesian = linear) by
          now apply item_polarity_unique with g x.
        discriminate.
      * destruct y as [ k | | | ].
        --- destruct item_polarity_is_dec with g linear k as [ H2 | H2 ].
            +++ destruct lift_var_list_is_dec with g ys as [ H3 | H3 ].
                *** left; now apply intuitionistic_app.
                *** right; intro Hf.
                    dependent destruction Hf.
                    ---- assert (cartesian = linear) by
                           now apply item_polarity_unique with g x.
                         discriminate.
                    ---- contradiction.
            +++ right; intro Hf.
                dependent destruction Hf.
                *** assert (cartesian = linear) by
                      now apply item_polarity_unique with g x.
                    discriminate.
                *** contradiction.
        --- right; intro Hf.
            dependent destruction Hf.
            assert (cartesian = linear) by
              now apply item_polarity_unique with g x.
            discriminate.
        --- right; intro Hf.
            dependent destruction Hf.
            assert (cartesian = linear) by
              now apply item_polarity_unique with g x.
            discriminate.
        --- right; intro Hf.
            dependent destruction Hf.
            assert (cartesian = linear) by
              now apply item_polarity_unique with g x.
            discriminate.
    + (* The head is not a cartesian variable, so this can't be an application;
         it may, however, be a return. *)
      destruct item_polarity_is_dec with g linear x as [ H2 | H2 ].
      * destruct lift_var_list_is_dec with g xs as [ H3 | H3 ].
        --- left; now apply intuitionistic_ret.
        --- right; intro Hf.
            dependent destruction Hf; contradiction.
      * right; intro Hf.
        dependent destruction Hf; contradiction.
  (* Case: bind. *)
  - (* This could be a local continuation or a closure definition. We note that
       those two things are mutually exclusive: if this is a local continuation
       then all the arguments must be cartesian and thus none of them may be
       used as a continuation; on the other hand, if this is a closure (like a
       thunk or a local function), then the only continuations will appear in
       the arguments and thus one of them must be used as a continuation. *)
    destruct ts as [ | t ts ].
    + (* Without parameters, this can only be a local continuation. *)
      destruct IHb1 with (linear :: g) as [ Hc1 | Hc1 ];
      destruct IHb2 with (repeat cartesian (length (@nil pseudoterm)) ++ g)
        as [ Hc2 | Hc2 ];
      try (left; apply intuitionistic_con; assumption);
      right; intro Hf; dependent destruction Hf; try contradiction;
      match goal with
      | H: _ ++ _ = [] |- _ =>
        apply app_eq_nil in H as [ _ H ]; discriminate
      end.
    + (* With parameters, we have to check both possibilities. *)
      assert (t :: ts <> []) as Hne by discriminate.
      destruct (exists_last Hne) as (ts', (u, Hts)).
      destruct IHb1 with (linear :: g) as [ Hc1 | Hc1 ];
      destruct IHb2 with (repeat cartesian (length (t :: ts)) ++ g)
        as [ Hc2 | Hc2 ];
      destruct IHb1 with (cartesian :: g) as [ Hf1 | Hf1 ];
      destruct IHb2 with (linear :: repeat cartesian (length ts') ++ consume g)
        as [ Hf2 | Hf2 ];
      try (left; apply intuitionistic_con; assumption);
      try (left; apply intuitionistic_fun with ts' u; assumption);
      right; intro Hf; dependent destruction Hf; try contradiction;
      match goal with
      | H: _ ++ [_] = _ |- _ =>
        rewrite Hts in H; apply app_inj_tail in H as [ ?H ?H ]; subst
      end; contradiction.
Qed.

Theorem intuitionistic_requires_escape:
  forall g,
  ~In linear g ->
  forall b,
  ~intuitionistic g b.
Proof.
  repeat intro.
  apply H; clear H.
  induction H0.
  (* Case: intuitionistic_ret. *)
  - clear H0 xs.
    induction H.
    + now left.
    + now right.
  (* Case: intuitionistic_app. *)
  - clear H0 H1 x ys.
    induction H.
    + now left.
    + now right.
  (* Case: intuitionistic_con. *)
  - (* Proceed by induction on the right. *)
    apply in_app_or in IHintuitionistic2 as [ ? | ? ].
    + exfalso.
      apply repeat_spec in H.
      inversion H.
    + assumption.
  (* Case: intuitionistic_fun. *)
  - (* Proceed by induction on the left. *)
    destruct IHintuitionistic1 as [ ? | ? ].
    + exfalso.
      inversion H0.
    + assumption.
Qed.

Lemma item_consume_cartesian_stable:
  forall g k,
  item cartesian g k ->
  item cartesian (consume g) k.
Proof.
  induction g; intros.
  - inversion H.
  - dependent destruction H; simpl.
    + constructor.
    + constructor.
      now apply IHg.
Qed.

Lemma anchor_is_intuitionistic:
  forall g,
  item linear g 0 ->
  intuitionistic (cartesian :: cartesian :: g) (jump 1 [bound 2; bound 0]).
Proof.
  intros.
  eapply intuitionistic_app with (ys := [_]); simpl.
  - now repeat constructor.
  - repeat constructor.
  - repeat constructor.
Qed.

(* TODO: move me, please! *)
Lemma bsmap_app:
  forall s xs ys k,
  bsmap s k (xs ++ ys) = bsmap s (length ys + k) xs ++ bsmap s k ys.
Proof.
  induction xs; simpl; intros.
  - reflexivity.
  - sigma; simpl.
    f_equal.
    + rewrite app_length.
      now rewrite Nat.add_assoc.
    + apply IHxs.
Qed.

Lemma consume_app:
  forall xs ys,
  consume (xs ++ ys) = consume xs ++ consume ys.
Proof.
  induction xs; simpl; intros.
  - reflexivity.
  - f_equal.
    apply IHxs.
Qed.

Lemma insert_consume_eat:
  forall ps n xs ys,
  insert ps n xs ys ->
  insert (consume ps) n (consume xs) (consume ys).
Proof.
  induction 1; intros.
  - rewrite consume_app.
    constructor.
  - simpl.
    now constructor.
Qed.

Local Lemma item_insert_lt_rev:
  forall {T} ts m g h,
  @insert T ts m g h ->
  forall n u,
  n < m ->
  @item T u h n ->
  @item T u g n.
Proof.
  induction 1; intros o u ?H ?H.
  - exfalso; lia.
  - destruct o as [ | o ].
    + dependent destruction H1.
      constructor.
    + dependent destruction H1.
      constructor.
      apply IHinsert.
      * lia.
      * assumption.
Qed.

Local Lemma item_remove_binding_lt:
  forall (p: polarity) (j: nat) (h g: list polarity),
  insert [p] j h g ->
  forall (q: polarity) (k: nat),
  k < j ->
  item q g k ->
  item q h k.
Proof.
  intros.
  now apply item_insert_lt_rev with (ts := [p]) (m := j) (h := g).
Qed.

Local Lemma item_remove_binding_ge:
  forall (p: polarity) (j: nat) (h g: list polarity),
  insert [p] j h g ->
  forall (q: polarity) (k: nat),
  k > j ->
  item q g k ->
  item q h (pred k).
Proof.
  intros.
  apply item_insert_ge_rev with (ts := [p]) (m := j) (h := g).
  - assumption.
  - lia.
  - replace (length [p] + pred k) with k by (simpl; lia).
    assumption.
Qed.

Local Lemma item_remove_binding:
  forall (p: polarity) (j: nat) (h g: list polarity),
  insert [p] j h g ->
  forall (q: polarity) (k: nat),
  item q g k ->
  j <> k ->
  exists n,
  subst (bound 0) j (bound k) = bound n /\ item q h n.
Proof.
  intros.
  destruct (le_gt_dec j k) as [ ?H | ?H ].
  - exists (pred k); split.
    + apply Metatheory.subst_bound_gt.
      lia.
    + apply item_remove_binding_ge with (p := p) (j := j) (g := g); auto.
      lia.
  - exists k; split.
    + apply Metatheory.subst_bound_lt.
      lia.
    + apply item_remove_binding_lt with (p := p) (j := j) (g := g); auto.
Qed.

Local Lemma lift_var_remove_binding:
  forall (p: polarity) (j: nat) (h g: list polarity),
  insert [p] j h g ->
  forall x,
  lift_var (item cartesian g) x ->
  not_free j x ->
  lift_var (item cartesian h) (subst (bound 0) j x).
Proof.
  intros p j h g ? x ? ?.
  dependent destruction H0.
  assert (j <> n) by now dependent destruction H1.
  destruct item_remove_binding with p j h g cartesian n as (m, (?, ?)); auto.
  rewrite H3.
  now constructor.
Qed.

Local Lemma lift_var_list_remove_binding:
  forall (p: polarity) (j: nat) (h g: list polarity),
  insert [p] j h g ->
  forall xs,
  Forall (lift_var (item cartesian g)) xs ->
  Forall (not_free j) xs ->
  Forall (lift_var (item cartesian h)) (map (subst (bound 0) j) xs).
Proof.
  intros until 1.
  induction xs; simpl; intros.
  - constructor.
  - constructor.
    + apply lift_var_remove_binding with p g.
      * assumption.
      * now apply Forall_inv with xs.
      * now apply Forall_inv with xs.
    + apply IHxs.
      * now apply Forall_inv_tail with a.
      * now apply Forall_inv_tail with a.
Qed.

Lemma intuitionistic_step_gc:
  forall h b,
  intuitionistic h b ->
  forall k,
  not_free k b ->
  forall p g,
  insert [p] k g h ->
  intuitionistic g (remove_binding k b).
Proof.
  (* Generalize our substitution a bit. *)
  unfold remove_binding; sigma.
  induction 1; intros.
  (* Case: intuitionistic_ret. *)
  - rename g0 into h, k0 into j.
    assert (Hk: j <> k).
    { dependent destruction H1.
      now dependent destruction H1. }
    assert (Hxs: Forall (not_free j) xs).
    { now dependent destruction H1. }
    replace (inst (subst_upn j (subst_cons (var 0) subst_ids)) (jump k xs))
      with (subst (bound 0) j (jump k xs)) by now sigma.
    rewrite Metatheory.subst_distributes_over_jump.
    destruct (item_remove_binding p j h g H2 linear k H Hk) as (m, (Heq, Hit)).
    rewrite Heq.
    apply intuitionistic_ret.
    + assumption.
    + now apply lift_var_list_remove_binding with (p := p) (g := g).
  (* Case: intuitionistic_app. *)
  - rename g0 into h, k0 into j.
    assert (Hx: j <> x).
    { dependent destruction H2.
      now dependent destruction H2. }
    assert (Hall: Forall (not_free j) (bound k :: ys)).
    { now dependent destruction H2. }
    assert (Hkf := Forall_inv Hall).
    assert (Hys := Forall_inv_tail Hall).
    assert (Hk: j <> k) by now dependent destruction Hkf.
    replace (inst (subst_upn j (subst_cons (var 0) subst_ids))
      (jump x (bound k :: ys)))
      with (subst (bound 0) j (jump x (bound k :: ys))) by now sigma.
    rewrite Metatheory.subst_distributes_over_jump.
    destruct (item_remove_binding p j h g H3 cartesian x H0 Hx)
      as (mx, (Heqx, Hitx)).
    destruct (item_remove_binding p j h g H3 linear k H Hk)
      as (mk, (Heqk, Hitk)).
    simpl.
    rewrite Heqx, Heqk.
    apply intuitionistic_app.
    + assumption.
    + assumption.
    + now apply lift_var_list_remove_binding with (p := p) (g := g).
  (* Case: intuitionistic_con. *)
  - sigma.
    dependent destruction H1.
    apply intuitionistic_con.
    + apply IHintuitionistic1 with p.
      * assumption.
      * now constructor.
    + apply IHintuitionistic2 with p.
      * assumption.
      * rewrite bsmap_length.
        replace (length ts) with (length (repeat cartesian (length ts))) at 1 by
          apply repeat_length.
        now apply insert_app.
  (* Case: intuitionistic_fun. *)
  - sigma; subst.
    dependent destruction H2.
    eapply intuitionistic_fun.
    + rewrite bsmap_app; simpl.
      now sigma.
    + apply IHintuitionistic1 with p.
      * assumption.
      * now constructor.
    + sigma.
      eapply IHintuitionistic2.
      * assumption.
      * rewrite app_length; simpl.
        rewrite <- Nat.add_assoc.
        rewrite Nat.add_comm.
        simpl; constructor.
        replace (length ts) with (length (repeat cartesian (length ts))) at 1 by
          apply repeat_length.
        rewrite Nat.add_comm.
        apply insert_app.
        now apply insert_consume_eat with (ps := [p]).
Qed.

Local Lemma consume_idempotent:
  forall g,
  consume (consume g) = consume g.
Proof.
  induction g; simpl.
  - reflexivity.
  - f_equal.
    + now destruct a.
    + assumption.
Qed.

Local Lemma consume_repeat_cartesian:
  forall n,
  consume (repeat cartesian n) = repeat cartesian n.
Proof.
  induction n; simpl.
  - reflexivity.
  - now f_equal.
Qed.

Local Lemma item_consume_cartesian_rev:
  forall g k,
  item cartesian (consume g) k ->
  item cartesian g k.
Proof.
  induction g; intros.
  - inversion H.
  - destruct k as [ | k ].
    + destruct a; simpl in H.
      * constructor.
      * dependent destruction H.
      * dependent destruction H.
    + simpl in H.
      dependent destruction H.
      constructor.
      now apply IHg.
Qed.

Local Lemma item_consume_linear_absurd:
  forall g k,
  item linear (consume g) k ->
  False.
Proof.
  induction g; intros.
  - inversion H.
  - destruct k as [ | k ].
    + destruct a; simpl in H; now dependent destruction H.
    + simpl in H.
      dependent destruction H.
      now apply IHg with k.
Qed.

Local Lemma item_unconsume:
  forall E G q k,
  q <> consumed ->
  item q (E ++ consume G) k ->
  item q (E ++ G) k.
Proof.
  induction E; simpl; intros.
  - destruct q.
    + apply item_consume_cartesian_rev.
      assumption.
    + exfalso.
      now apply item_consume_linear_absurd with G k.
    + now exfalso.
  - destruct k as [ | k ].
    + dependent destruction H0.
      constructor.
    + dependent destruction H0.
      constructor.
      now apply IHE.
Qed.

Local Lemma lift_var_unconsume:
  forall E G xs,
  Forall (lift_var (item cartesian (E ++ consume G))) xs ->
  Forall (lift_var (item cartesian (E ++ G))) xs.
Proof.
  induction xs; intros.
  - constructor.
  - assert (Ha := Forall_inv H).
    assert (Has := Forall_inv_tail H).
    dependent destruction Ha.
    constructor.
    + constructor.
      apply item_unconsume with (E := E) (G := G).
      * discriminate.
      * assumption.
    + now apply IHxs.
Qed.

Local Lemma intuitionistic_unconsume:
  forall g e,
  intuitionistic g e ->
  forall E G,
  g = E ++ consume G ->
  intuitionistic (E ++ G) e.
Proof.
  induction 1; intros E G ?; subst.
  (* Case: intuitionistic_ret. *)
  - apply intuitionistic_ret.
    + apply item_unconsume with (E := E) (G := G).
      * discriminate.
      * assumption.
    + now apply lift_var_unconsume with (E := E) (G := G).
  (* Case: intuitionistic_app. *)
  - apply intuitionistic_app.
    + apply item_unconsume with (E := E) (G := G).
      * discriminate.
      * assumption.
    + apply item_unconsume with (E := E) (G := G).
      * discriminate.
      * assumption.
    + now apply lift_var_unconsume with (E := E) (G := G).
  (* Case: intuitionistic_con. *)
  - apply intuitionistic_con.
    + now apply IHintuitionistic1 with (E := linear :: E) (G := G).
    + rewrite app_assoc.
      apply IHintuitionistic2 with (E := repeat cartesian (length ts) ++ E)
        (G := G).
      now rewrite app_assoc.
  (* Case: intuitionistic_fun. *)
  - apply intuitionistic_fun with ts u.
    + reflexivity.
    + now apply IHintuitionistic1 with (E := cartesian :: E) (G := G).
    + rewrite consume_app, app_assoc.
      apply IHintuitionistic2 with
        (E := linear :: repeat cartesian (length ts) ++ consume E)
        (G := consume G).
      rewrite consume_app, consume_idempotent.
      now rewrite app_assoc.
Qed.

Local Lemma consume_length:
  forall g,
  length (consume g) = length g.
Proof.
  intros.
  apply map_length.
Qed.

Local Lemma traverse_list_app:
  forall {T} f k xs ys,
  @traverse_list T f k (xs ++ ys) =
    traverse_list f (length ys + k) xs ++ traverse_list f k ys.
Proof.
  induction xs; simpl; intros.
  - reflexivity.
  - rewrite IHxs.
    f_equal.
    rewrite app_length.
    do 2 rewrite Metatheory.traverse_list_length.
    f_equal.
    lia.
Qed.

Local Lemma lift_var_lift:
  forall (ps: list polarity) (j: nat) (g h: list polarity),
  insert ps j g h ->
  forall x,
  lift_var (item cartesian g) x ->
  lift_var (item cartesian h) (lift (length ps) j x).
Proof.
  intros.
  dependent destruction H0.
  destruct (le_gt_dec j n) as [ ?H | ?H ].
  - rewrite Metatheory.lift_bound_ge by lia.
    constructor.
    apply item_insert_ge with (ts := ps) (m := j) (g := g); auto.
  - rewrite Metatheory.lift_bound_lt by lia.
    constructor.
    apply item_insert_lt with (ts := ps) (m := j) (g := g); auto.
Qed.

Local Lemma lift_var_list_lift:
  forall (ps: list polarity) (j: nat) (g h: list polarity),
  insert ps j g h ->
  forall xs,
  Forall (lift_var (item cartesian g)) xs ->
  Forall (lift_var (item cartesian h)) (map (lift (length ps) j) xs).
Proof.
  intros until 1.
  induction xs; simpl; intros.
  - constructor.
  - constructor.
    + apply lift_var_lift with (g := g).
      * assumption.
      * now apply Forall_inv with xs.
    + apply IHxs.
      now apply Forall_inv_tail with a.
Qed.

Local Lemma intuitionistic_lift:
  forall g e,
  intuitionistic g e ->
  forall ps j h,
  insert ps j g h ->
  intuitionistic h (lift (length ps) j e).
Proof.
  induction 1; intros ps j i ?.
  (* Case: intuitionistic_ret. *)
  - rewrite Metatheory.lift_distributes_over_jump.
    destruct (le_gt_dec j k) as [ ?H | ?H ];
    [ rewrite Metatheory.lift_bound_ge by lia
    | rewrite Metatheory.lift_bound_lt by lia ];
    apply intuitionistic_ret;
    solve
      [ apply item_insert_ge with (ts := ps) (m := j) (g := g); auto
      | apply item_insert_lt with (ts := ps) (m := j) (g := g); auto
      | now apply lift_var_list_lift with (ps := ps) (j := j) (g := g) ].
  (* Case: intuitionistic_app. *)
  - rewrite Metatheory.lift_distributes_over_jump; simpl.
    destruct (le_gt_dec j x) as [ ?H | ?H ];
    destruct (le_gt_dec j k) as [ ?H | ?H ];
    repeat first
      [ rewrite Metatheory.lift_bound_ge by lia
      | rewrite Metatheory.lift_bound_lt by lia ];
    apply intuitionistic_app;
    solve
      [ apply item_insert_ge with (ts := ps) (m := j) (g := g); auto
      | apply item_insert_lt with (ts := ps) (m := j) (g := g); auto
      | now apply lift_var_list_lift with (ps := ps) (j := j) (g := g) ].
  (* Case: intuitionistic_con. *)
  - rewrite Metatheory.lift_distributes_over_bind.
    apply intuitionistic_con.
    + apply IHintuitionistic1.
      now constructor.
    + rewrite Metatheory.traverse_list_length.
      apply IHintuitionistic2.
      replace (j + length ts) with (length (repeat cartesian (length ts)) + j)
        by (rewrite repeat_length; lia).
      now apply insert_app.
  (* Case: intuitionistic_fun. *)
  - subst.
    rewrite Metatheory.lift_distributes_over_bind.
    apply intuitionistic_fun with
      (ts := traverse_list (lift (length ps)) (S j) ts)
      (u := lift (length ps) j u).
    + rewrite traverse_list_app.
      reflexivity.
    + apply IHintuitionistic1.
      now constructor.
    + rewrite Metatheory.traverse_list_length.
      replace (j + length (ts ++ [u])) with
        (S (length (repeat cartesian (length ts)) + j))
        by (rewrite app_length, repeat_length; simpl; lia).
      replace (length ps) with (length (consume ps)) by apply consume_length.
      apply IHintuitionistic2.
      constructor.
      apply insert_app.
      now apply insert_consume_eat.
Qed.

Local Lemma item_insert_self:
  forall {T} (ts: list T) j h g,
  insert ts j h g ->
  forall p,
  ts = [p] ->
  item p g j.
Proof.
  induction 1; intros p ?; subst.
  - now constructor.
  - constructor.
    now apply IHinsert.
Qed.

Local Lemma item_subst_var:
  forall (p: polarity) (j: nat) (h g: list polarity),
  insert [p] j h g ->
  forall (q: polarity) (n: nat),
  item q g n ->
  j <> n ->
  forall y,
  exists m,
  subst y j (bound n) = bound m /\ item q h m.
Proof.
  intros.
  destruct (le_gt_dec j n) as [ ?H | ?H ].
  - exists (pred n); split.
    + apply Metatheory.subst_bound_gt.
      lia.
    + apply item_remove_binding_ge with (p := p) (j := j) (g := g); auto.
      lia.
  - exists n; split.
    + apply Metatheory.subst_bound_lt.
      lia.
    + apply item_remove_binding_lt with (p := p) (j := j) (g := g); auto.
Qed.

Local Lemma item_subst_cartesian:
  forall (j: nat) (h g: list polarity),
  insert [cartesian] j h g ->
  forall k,
  item cartesian h (j + k) ->
  forall n,
  item cartesian g n ->
  exists m,
  subst (bound k) j (bound n) = bound m /\ item cartesian h m.
Proof.
  intros.
  destruct (Nat.eq_dec j n) as [ ?H | ?H ].
  - exists (j + k); split.
    + rewrite <- H2.
      rewrite Metatheory.subst_bound_eq by reflexivity.
      apply Metatheory.lift_bound_ge.
      lia.
    + assumption.
  - now apply item_subst_var with (p := cartesian) (g := g) (q := cartesian).
Qed.

Local Lemma lift_var_subst:
  forall (j: nat) (h g: list polarity),
  insert [cartesian] j h g ->
  forall k,
  item cartesian h (j + k) ->
  forall x,
  lift_var (item cartesian g) x ->
  lift_var (item cartesian h) (subst (bound k) j x).
Proof.
  intros.
  dependent destruction H1.
  destruct item_subst_cartesian with j h g k n as (m, (?, ?)); auto.
  rewrite H2.
  now constructor.
Qed.

Local Lemma lift_var_list_subst:
  forall (j: nat) (h g: list polarity),
  insert [cartesian] j h g ->
  forall k,
  item cartesian h (j + k) ->
  forall xs,
  Forall (lift_var (item cartesian g)) xs ->
  Forall (lift_var (item cartesian h)) (map (subst (bound k) j) xs).
Proof.
  intros until 2.
  induction xs; simpl; intros.
  - constructor.
  - constructor.
    + apply lift_var_subst with (g := g); auto.
      now apply Forall_inv with xs.
    + apply IHxs.
      now apply Forall_inv_tail with a.
Qed.

Local Lemma intuitionistic_subst:
  forall g e,
  intuitionistic g e ->
  forall j h,
  insert [cartesian] j h g ->
  forall k,
  item cartesian h (j + k) ->
  intuitionistic h (subst (bound k) j e).
Proof.
  induction 1; intros j i Hins m Hm.
  (* Case: intuitionistic_ret. *)
  - rewrite Metatheory.subst_distributes_over_jump.
    assert (Hne: j <> k).
    { intro Heq.
      assert (Hc: item cartesian g k).
      { rewrite <- Heq.
        apply item_insert_self with (ts := [cartesian]) (h := i).
        - assumption.
        - reflexivity. }
      assert (cartesian = linear) by now apply item_polarity_unique with g k.
      discriminate. }
    destruct item_subst_var with cartesian j i g linear k (bound m)
      as (n, (Heq, Hit)); auto.
    rewrite Heq.
    apply intuitionistic_ret.
    + assumption.
    + now apply lift_var_list_subst with (j := j) (g := g).
  (* Case: intuitionistic_app. *)
  - rewrite Metatheory.subst_distributes_over_jump; simpl.
    assert (Hne: j <> k).
    { intro Heq.
      assert (Hc: item cartesian g k).
      { rewrite <- Heq.
        apply item_insert_self with (ts := [cartesian]) (h := i).
        - assumption.
        - reflexivity. }
      assert (cartesian = linear) by now apply item_polarity_unique with g k.
      discriminate. }
    destruct item_subst_var with cartesian j i g linear k (bound m)
      as (n, (Heq1, Hit1)); auto.
    destruct item_subst_cartesian with j i g m x as (o, (Heq2, Hit2)); auto.
    rewrite Heq1, Heq2.
    apply intuitionistic_app.
    + assumption.
    + assumption.
    + now apply lift_var_list_subst with (j := j) (g := g).
  (* Case: intuitionistic_con. *)
  - rewrite Metatheory.subst_distributes_over_bind.
    apply intuitionistic_con.
    + apply IHintuitionistic1.
      * now constructor.
      * simpl; now constructor.
    + rewrite Metatheory.traverse_list_length.
      apply IHintuitionistic2.
      * replace (j + length ts) with (length (repeat cartesian (length ts)) + j)
          by (rewrite repeat_length; lia).
        now apply insert_app.
      * replace (j + length ts + m) with (j + m + length (repeat cartesian
          (length ts))) by (rewrite repeat_length; lia).
        now apply item_insert_head.
  (* Case: intuitionistic_fun. *)
  - subst.
    rewrite Metatheory.subst_distributes_over_bind.
    apply intuitionistic_fun with
      (ts := traverse_list (subst (bound m)) (S j) ts)
      (u := subst (bound m) j u).
    + rewrite traverse_list_app.
      reflexivity.
    + apply IHintuitionistic1.
      * now constructor.
      * simpl; now constructor.
    + rewrite Metatheory.traverse_list_length.
      replace (j + length (ts ++ [u])) with
        (S (length (repeat cartesian (length ts)) + j))
        by (rewrite app_length, repeat_length; simpl; lia).
      apply IHintuitionistic2.
      * constructor.
        apply insert_app.
        now apply insert_consume_eat with (ps := [cartesian]).
      * replace (S (length (repeat cartesian (length ts)) + j) + m) with
          (S (j + m + length (repeat cartesian (length ts))))
          by (rewrite repeat_length; lia).
        constructor.
        apply item_insert_head.
        now apply item_consume_cartesian_stable.
Qed.

Local Lemma intuitionistic_apply_parameters:
  forall xs G,
  Forall (lift_var (item cartesian G)) xs ->
  forall E e,
  intuitionistic (E ++ repeat cartesian (length xs) ++ G) e ->
  intuitionistic (E ++ G) (apply_parameters xs (length E) e).
Proof.
  intros xs; induction xs; intros G ? E e ?.
  - rewrite Metatheory.apply_parameters_nil.
    now simpl in H0.
  - simpl in H0.
    assert (Ha := Forall_inv H).
    assert (Has := Forall_inv_tail H).
    dependent destruction Ha.
    rewrite Metatheory.apply_parameters_cons.
    apply intuitionistic_subst with (g := E ++ cartesian :: G).
    + replace (1 + length E) with (length (E ++ [cartesian])) by
        (rewrite app_length; simpl; lia).
      replace (E ++ cartesian :: G) with ((E ++ [cartesian]) ++ G) by
        (now rewrite <- app_assoc).
      apply IHxs.
      * assumption.
      * rewrite <- app_assoc.
        now simpl.
    + replace (length E) with (length E + 0) by lia.
      apply insert_app.
      constructor.
    + rewrite Nat.add_comm.
      now apply item_insert_head.
Qed.

Local Lemma intuitionistic_context_split:
  forall (r: context) g e,
  intuitionistic g (r e) ->
  exists us g',
  length us = #r /\
  (g' = g \/ g' = consume g) /\
  intuitionistic (us ++ g') e /\
  (forall f, intuitionistic (us ++ g') f -> intuitionistic g (r f)).
Proof.
  induction r; intros g e ?; simpl in H |- *.
  (* Case: context_hole. *)
  - exists (@nil polarity), g.
    repeat split.
    + now left.
    + assumption.
    + now simpl.
  (* Case: context_left. *)
  - dependent destruction H.
    (* Subcase: intuitionistic_con. *)
    + destruct IHr with (linear :: g) e as
        (us, (g', (Hlen, (Hor, (Hin, Hrep))))); auto.
      destruct Hor as [ ? | ? ]; subst.
      * exists (us ++ [linear]), g.
        repeat split.
        --- rewrite app_length; simpl; lia.
        --- now left.
        --- now rewrite <- app_assoc.
        --- intros f Hf.
            apply intuitionistic_con.
            +++ apply Hrep.
                now rewrite <- app_assoc in Hf.
            +++ assumption.
      * exists (us ++ [consumed]), (consume g).
        repeat split.
        --- rewrite app_length; simpl; lia.
        --- now right.
        --- rewrite <- app_assoc.
            now simpl in Hin.
        --- intros f Hf.
            apply intuitionistic_con.
            +++ apply Hrep.
                rewrite <- app_assoc in Hf.
                now simpl.
            +++ assumption.
    (* Subcase: intuitionistic_fun. *)
    + destruct IHr with (cartesian :: g) e as
        (us, (g', (Hlen, (Hor, (Hin, Hrep))))); auto.
      destruct Hor as [ ? | ? ]; subst.
      * exists (us ++ [cartesian]), g.
        repeat split.
        --- rewrite app_length; simpl; lia.
        --- now left.
        --- now rewrite <- app_assoc.
        --- intros f Hf.
            apply intuitionistic_fun with ts0 u.
            +++ reflexivity.
            +++ apply Hrep.
                now rewrite <- app_assoc in Hf.
            +++ assumption.
      * exists (us ++ [cartesian]), (consume g).
        repeat split.
        --- rewrite app_length; simpl; lia.
        --- now right.
        --- rewrite <- app_assoc.
            now simpl in Hin.
        --- intros f Hf.
            apply intuitionistic_fun with ts0 u.
            +++ reflexivity.
            +++ apply Hrep.
                rewrite <- app_assoc in Hf.
                now simpl.
            +++ assumption.
  (* Case: context_right. *)
  - dependent destruction H.
    (* Subcase: intuitionistic_con. *)
    + destruct IHr with (repeat cartesian (length ts) ++ g) e as
        (us, (g', (Hlen, (Hor, (Hin, Hrep))))); auto.
      destruct Hor as [ ? | ? ]; subst.
      * exists (us ++ repeat cartesian (length ts)), g.
        repeat split.
        --- rewrite app_length, repeat_length; lia.
        --- now left.
        --- now rewrite <- app_assoc.
        --- intros f Hf.
            apply intuitionistic_con.
            +++ assumption.
            +++ apply Hrep.
                now rewrite <- app_assoc in Hf.
      * exists (us ++ repeat cartesian (length ts)), (consume g).
        repeat split.
        --- rewrite app_length, repeat_length; lia.
        --- now right.
        --- rewrite <- app_assoc.
            rewrite consume_app, consume_repeat_cartesian in Hin.
            assumption.
        --- intros f Hf.
            apply intuitionistic_con.
            +++ assumption.
            +++ apply Hrep.
                rewrite <- app_assoc in Hf.
                rewrite consume_app, consume_repeat_cartesian.
                assumption.
    (* Subcase: intuitionistic_fun. *)
    + destruct IHr with
        (linear :: repeat cartesian (length ts0) ++ consume g) e as
        (us, (g', (Hlen, (Hor, (Hin, Hrep))))); auto.
      destruct Hor as [ ? | ? ]; subst.
      * exists (us ++ linear :: repeat cartesian (length ts0)), (consume g).
        repeat split.
        --- rewrite app_length, app_length; simpl.
            rewrite repeat_length.
            lia.
        --- now right.
        --- now rewrite <- app_assoc.
        --- intros f Hf.
            apply intuitionistic_fun with ts0 u.
            +++ reflexivity.
            +++ assumption.
            +++ apply Hrep.
                now rewrite <- app_assoc in Hf.
      * exists (us ++ consumed :: repeat cartesian (length ts0)), (consume g).
        repeat split.
        --- rewrite app_length, app_length; simpl.
            rewrite repeat_length.
            lia.
        --- now right.
        --- rewrite <- app_assoc.
            simpl in Hin |- *.
            rewrite consume_app, consume_repeat_cartesian,
              consume_idempotent in Hin.
            assumption.
        --- intros f Hf.
            apply intuitionistic_fun with ts0 u.
            +++ reflexivity.
            +++ assumption.
            +++ apply Hrep.
                rewrite <- app_assoc in Hf.
                simpl in Hf |- *.
                rewrite consume_app, consume_repeat_cartesian,
                  consume_idempotent.
                assumption.
Qed.

Local Lemma item_drop_prefix:
  forall {T} (us g: list T) p n,
  @item T p (us ++ g) (length us + n) ->
  @item T p g n.
Proof.
  induction us; simpl; intros.
  - assumption.
  - dependent destruction H.
    now apply IHus.
Qed.

Local Lemma lift_var_list_subst_gen:
  forall (p: polarity) (j: nat) (h g: list polarity),
  insert [p] j h g ->
  p <> cartesian ->
  forall y xs,
  Forall (lift_var (item cartesian g)) xs ->
  Forall (lift_var (item cartesian h)) (map (subst y j) xs).
Proof.
  intros p j h g Hins Hp y.
  assert (Hj: item p g j).
  { apply item_insert_self with (ts := [p]) (h := h).
    - assumption.
    - reflexivity. }
  induction xs; simpl; intros Hxs.
  - constructor.
  - assert (Ha := Forall_inv Hxs).
    assert (Has := Forall_inv_tail Hxs).
    dependent destruction Ha.
    assert (Hne: j <> n).
    { intro Heq.
      apply Hp.
      apply item_polarity_unique with g j.
      - assumption.
      - rewrite Heq.
        assumption. }
    destruct item_subst_var with p j h g cartesian n y as (m, (Heq, Hit));
      auto.
    rewrite Heq.
    constructor.
    + now constructor.
    + now apply IHxs.
Qed.

Local Lemma intuitionistic_subst_consumed:
  forall g e,
  intuitionistic g e ->
  forall j h,
  insert [consumed] j h g ->
  forall y,
  intuitionistic h (subst y j e).
Proof.
  induction 1; intros j i Hins y.
  (* Case: intuitionistic_ret. *)
  - rewrite Metatheory.subst_distributes_over_jump.
    assert (Hj: item consumed g j).
    { apply item_insert_self with (ts := [consumed]) (h := i).
      - assumption.
      - reflexivity. }
    assert (Hne: j <> k).
    { intro Hjk.
      assert (consumed = linear).
      { apply item_polarity_unique with g j.
        - assumption.
        - rewrite Hjk.
          assumption. }
      discriminate. }
    destruct item_subst_var with consumed j i g linear k y as (n, (Heq, Hit));
      auto.
    rewrite Heq.
    apply intuitionistic_ret.
    + assumption.
    + apply lift_var_list_subst_gen with (p := consumed) (g := g); auto.
      discriminate.
  (* Case: intuitionistic_app. *)
  - rewrite Metatheory.subst_distributes_over_jump; simpl.
    assert (Hj: item consumed g j).
    { apply item_insert_self with (ts := [consumed]) (h := i).
      - assumption.
      - reflexivity. }
    assert (Hnek: j <> k).
    { intro Hjk.
      assert (consumed = linear).
      { apply item_polarity_unique with g j.
        - assumption.
        - rewrite Hjk.
          assumption. }
      discriminate. }
    assert (Hnex: j <> x).
    { intro Hjx.
      assert (consumed = cartesian).
      { apply item_polarity_unique with g j.
        - assumption.
        - rewrite Hjx.
          assumption. }
      discriminate. }
    destruct item_subst_var with consumed j i g linear k y as (n, (Heq1, Hit1));
      auto.
    destruct item_subst_var with consumed j i g cartesian x y
      as (o, (Heq2, Hit2)); auto.
    rewrite Heq1, Heq2.
    apply intuitionistic_app.
    + assumption.
    + assumption.
    + apply lift_var_list_subst_gen with (p := consumed) (g := g); auto.
      discriminate.
  (* Case: intuitionistic_con. *)
  - rewrite Metatheory.subst_distributes_over_bind.
    apply intuitionistic_con.
    + apply IHintuitionistic1.
      now constructor.
    + rewrite Metatheory.traverse_list_length.
      apply IHintuitionistic2.
      replace (j + length ts) with (length (repeat cartesian (length ts)) + j)
        by (rewrite repeat_length; lia).
      now apply insert_app.
  (* Case: intuitionistic_fun. *)
  - subst.
    rewrite Metatheory.subst_distributes_over_bind.
    apply intuitionistic_fun with
      (ts := traverse_list (subst y) (S j) ts)
      (u := subst y j u).
    + rewrite traverse_list_app.
      reflexivity.
    + apply IHintuitionistic1.
      now constructor.
    + rewrite Metatheory.traverse_list_length.
      replace (j + length (ts ++ [u])) with
        (S (length (repeat cartesian (length ts)) + j))
        by (rewrite app_length, repeat_length; simpl; lia).
      apply IHintuitionistic2.
      constructor.
      apply insert_app.
      now apply insert_consume_eat with (ps := [consumed]).
Qed.

Local Lemma item_subst_linear:
  forall (j: nat) (h g: list polarity),
  insert [linear] j h g ->
  forall k,
  item linear h (j + k) ->
  forall n,
  item linear g n ->
  exists m,
  subst (bound k) j (bound n) = bound m /\ item linear h m.
Proof.
  intros.
  destruct (Nat.eq_dec j n) as [ ?H | ?H ].
  - exists (j + k); split.
    + rewrite <- H2.
      rewrite Metatheory.subst_bound_eq by reflexivity.
      apply Metatheory.lift_bound_ge.
      lia.
    + assumption.
  - now apply item_subst_var with (p := linear) (g := g) (q := linear).
Qed.

Local Lemma intuitionistic_subst_linear:
  forall g e,
  intuitionistic g e ->
  forall j h,
  insert [linear] j h g ->
  forall k,
  item linear h (j + k) ->
  intuitionistic h (subst (bound k) j e).
Proof.
  induction 1; intros j i Hins m Hm.
  (* Case: intuitionistic_ret. *)
  - rewrite Metatheory.subst_distributes_over_jump.
    destruct item_subst_linear with j i g m k as (n, (Heq, Hit)); auto.
    rewrite Heq.
    apply intuitionistic_ret.
    + assumption.
    + apply lift_var_list_subst_gen with (p := linear) (g := g); auto.
      discriminate.
  (* Case: intuitionistic_app. *)
  - rewrite Metatheory.subst_distributes_over_jump; simpl.
    assert (Hj: item linear g j).
    { apply item_insert_self with (ts := [linear]) (h := i).
      - assumption.
      - reflexivity. }
    assert (Hnex: j <> x).
    { intro Hjx.
      assert (linear = cartesian).
      { apply item_polarity_unique with g j.
        - assumption.
        - rewrite Hjx.
          assumption. }
      discriminate. }
    destruct item_subst_linear with j i g m k as (n, (Heq1, Hit1)); auto.
    destruct item_subst_var with linear j i g cartesian x (bound m)
      as (o, (Heq2, Hit2)); auto.
    rewrite Heq1, Heq2.
    apply intuitionistic_app.
    + assumption.
    + assumption.
    + apply lift_var_list_subst_gen with (p := linear) (g := g); auto.
      discriminate.
  (* Case: intuitionistic_con. *)
  - rewrite Metatheory.subst_distributes_over_bind.
    apply intuitionistic_con.
    + apply IHintuitionistic1.
      * now constructor.
      * simpl; now constructor.
    + rewrite Metatheory.traverse_list_length.
      apply IHintuitionistic2.
      * replace (j + length ts) with (length (repeat cartesian (length ts)) + j)
          by (rewrite repeat_length; lia).
        now apply insert_app.
      * replace (j + length ts + m) with (j + m + length (repeat cartesian
          (length ts))) by (rewrite repeat_length; lia).
        now apply item_insert_head.
  (* Case: intuitionistic_fun. *)
  - subst.
    rewrite Metatheory.subst_distributes_over_bind.
    apply intuitionistic_fun with
      (ts := traverse_list (subst (bound m)) (S j) ts)
      (u := subst (bound m) j u).
    + rewrite traverse_list_app.
      reflexivity.
    + apply IHintuitionistic1.
      * now constructor.
      * simpl; now constructor.
    + rewrite Metatheory.traverse_list_length.
      replace (j + length (ts ++ [u])) with
        (S (length (repeat cartesian (length ts)) + j))
        by (rewrite app_length, repeat_length; simpl; lia).
      apply intuitionistic_subst_consumed with
        (g := linear :: repeat cartesian (length ts) ++ consume g).
      * assumption.
      * constructor.
        apply insert_app.
        now apply insert_consume_eat with (ps := [linear]).
Qed.

Lemma intuitionistic_step:
  forall b c,
  step b c ->
  forall g,
  intuitionistic g b ->
  intuitionistic g c.
Proof.
  induction 1; intros.
  (* Case: step_ctxjmp. *)
  - dependent destruction H0.
    + apply intuitionistic_con.
      * destruct intuitionistic_context_split with h (linear :: g)
          (jump #h xs) as (us, (g', (Hlen, (Hor, (Hin, Hrep))))); auto.
        apply Hrep.
        dependent destruction Hin.
        (* Subcase: intuitionistic_ret. *)
        -- assert (Hz: item linear g' 0).
           { apply item_drop_prefix with us.
             rewrite Nat.add_0_r, Hlen.
             assumption. }
           assert (Hgg: g' = linear :: g).
           { destruct Hor as [ ?H | ?H ]; auto.
             exfalso; subst g'; simpl in Hz.
             now dependent destruction Hz. }
           subst g'.
           assert (Hlift: intuitionistic (repeat cartesian (length ts) ++
             us ++ linear :: g) (lift (S #h) (length ts) c)).
           { replace (S #h) with (length (us ++ [linear])) by
               (rewrite app_length, Hlen; simpl; lia).
             apply intuitionistic_lift with
               (g := repeat cartesian (length ts) ++ g).
             - assumption.
             - replace (repeat cartesian (length ts) ++ us ++ linear :: g)
                 with (repeat cartesian (length ts) ++ (us ++ [linear]) ++ g)
                 by (now rewrite <- app_assoc).
               replace (length ts) with
                 (length (repeat cartesian (length ts)) + 0) at 1 by
                 (rewrite repeat_length; lia).
               apply insert_app.
               constructor. }
           apply intuitionistic_apply_parameters with (E := []).
           ++ assumption.
           ++ rewrite H.
              exact Hlift.
        (* Subcase: intuitionistic_app (absurd). *)
        -- exfalso.
           assert (Hz: item cartesian g' 0).
           { apply item_drop_prefix with us.
             rewrite Nat.add_0_r, Hlen.
             assumption. }
           destruct Hor as [ ?H | ?H ]; subst g'; simpl in Hz;
             now dependent destruction Hz.
      * assumption.
    + rename ts0 into ts.
      apply intuitionistic_fun with ts u.
      * reflexivity.
      * destruct intuitionistic_context_split with h (cartesian :: g)
          (jump #h xs) as (us, (g', (Hlen, (Hor, (Hin, Hrep))))); auto.
        apply Hrep.
        assert (Htsu: length (ts ++ [u]) = S (length ts)) by
          (rewrite app_length; simpl; lia).
        rewrite Htsu.
        dependent destruction Hin.
        (* Subcase: intuitionistic_ret (absurd). *)
        -- exfalso.
           assert (Hz: item linear g' 0).
           { apply item_drop_prefix with us.
             rewrite Nat.add_0_r, Hlen.
             assumption. }
           destruct Hor as [ ?H | ?H ]; subst g'; simpl in Hz;
             now dependent destruction Hz.
        (* Subcase: intuitionistic_app. *)
        -- assert (Hys: length ys = length ts).
           { rewrite app_length in H; simpl in H.
             lia. }
           assert (Hlift0: intuitionistic (linear :: repeat cartesian
             (length ts) ++ us ++ cartesian :: consume g)
             (lift (S #h) (S (length ts)) c)).
           { replace (S #h) with (length (us ++ [cartesian])) by
               (rewrite app_length, Hlen; simpl; lia).
             apply intuitionistic_lift with
               (g := linear :: repeat cartesian (length ts) ++ consume g).
             - assumption.
             - replace (linear :: repeat cartesian (length ts) ++
                 us ++ cartesian :: consume g)
                 with (linear :: repeat cartesian (length ts) ++
                 (us ++ [cartesian]) ++ consume g) by
                 (now rewrite <- app_assoc).
               constructor.
               replace (length ts) with
                 (length (repeat cartesian (length ts)) + 0) at 1 by
                 (rewrite repeat_length; lia).
               apply insert_app.
               constructor. }
           assert (Hlift: intuitionistic (linear :: repeat cartesian
             (length ts) ++ us ++ g') (lift (S #h) (S (length ts)) c)).
           { destruct Hor as [ ?H | ?H ]; subst g'.
             - replace (linear :: repeat cartesian (length ts) ++
                 us ++ cartesian :: g)
                 with ((linear :: repeat cartesian (length ts) ++
                 us ++ [cartesian]) ++ g) by
                 (simpl; now rewrite <- app_assoc, <- app_assoc).
               apply intuitionistic_unconsume with
                 ((linear :: repeat cartesian (length ts) ++
                 us ++ [cartesian]) ++ consume g).
               + simpl.
                 rewrite <- app_assoc, <- app_assoc.
                 exact Hlift0.
               + reflexivity.
             - exact Hlift0. }
           rewrite Metatheory.apply_parameters_cons.
           apply intuitionistic_subst_linear with (g := linear :: us ++ g').
           ++ apply intuitionistic_apply_parameters with (E := [linear]).
              +++ assumption.
              +++ rewrite Hys.
                  exact Hlift.
           ++ constructor.
           ++ simpl.
              assumption.
      * assumption.
  (* Case: step_gc. *)
  - dependent destruction H0.
    + apply intuitionistic_step_gc with (linear :: g) linear.
      * assumption.
      * assumption.
      * constructor.
    + apply intuitionistic_step_gc with (cartesian :: g) cartesian.
      * assumption.
      * assumption.
      * constructor.
  (* Case: step_bind_left. *)
  - dependent destruction H0.
    + apply intuitionistic_con.
      * now apply IHstep.
      * assumption.
    + rename ts0 into ts.
      apply intuitionistic_fun with ts u.
      * reflexivity.
      * now apply IHstep.
      * assumption.
  (* Case: step_bind_right. *)
  - dependent destruction H0.
    + apply intuitionistic_con.
      * assumption.
      * now apply IHstep.
    + rename ts0 into ts.
      apply intuitionistic_fun with ts u.
      * reflexivity.
      * assumption.
      * now apply IHstep.
Qed.

Require Import Local.Lambda.PlotkinCBV.

Local Lemma technical1:
  forall g t e,
  (forall k, free k (abstraction t e) -> item cartesian (linear :: g) (S k)) ->
  forall k,
  free k (lift 1 1 e) ->
  item cartesian (cartesian :: consumed :: consume g) k.
Proof.
  intros.
  (* Notice that if k is zero then this is trivial. *)
  destruct k.
  - constructor.
  - (* Now, k can't be zero as this contradicts H0. *)
    destruct k.
    + exfalso.
      apply H0.
      apply lifting_more_than_n_makes_not_free_n; auto.
    + (* For the general case, we can proceed by our hypothesis. *)
      do 2 constructor.
      apply item_consume_cartesian_stable.
      (* Proceed by steps, of course. *)
      assert (free k (abstraction t e)).
      * intro; apply H0; clear H0.
        dependent destruction H1.
        replace (S (S n)) with (n + 1 + 1) by lia.
        apply not_free_lift.
        now rewrite Nat.add_comm.
      * apply H in H1.
        now dependent destruction H1.
Qed.

Local Lemma technical2:
  forall g f x,
  (forall k, free k (application f x) -> item cartesian (linear :: g) (S k)) ->
  forall k,
  free k (lift 1 0 f) ->
  item cartesian (linear :: g) k.
Proof.
  intros.
  (* Clearly, k can't ever be zero. *)
  destruct k.
  - exfalso.
    apply H0.
    apply lifting_more_than_n_makes_not_free_n; auto.
  - (* Proceed as the general case above. *)
    constructor.
    assert (free k (application f x)).
    + intro; apply H0; clear H0.
      dependent destruction H1.
      replace (S n) with (n + 1 + 0) by lia.
      apply not_free_lift.
      now rewrite Nat.add_comm.
    + apply H in H1.
      now dependent destruction H1.
Qed.

Local Lemma technical3:
  forall g f x,
  (forall k, free k (application f x) -> item cartesian (linear :: g) (S k)) ->
  forall k,
  free k (lift 2 0 x) ->
  forall p,
  item cartesian (cartesian :: p :: g) k.
Proof.
  intros.
  (* Similar to the above, k can't possibly be zero. *)
  destruct k.
  - exfalso.
    apply H0.
    apply lifting_more_than_n_makes_not_free_n; auto with arith.
  - (* Yet again, k can't be zero. *)
    destruct k.
    + exfalso.
      apply H0.
      apply lifting_more_than_n_makes_not_free_n; auto.
    + (* Now, proceed once more by the general case as above. *)
      do 2 constructor.
      assert (free k (application f x)).
      * intro; apply H0; clear H0.
        dependent destruction H1.
        replace (S (S n)) with (n + 2 + 0) by lia.
        apply not_free_lift.
        now rewrite Nat.add_comm.
      * apply H in H1.
        now dependent destruction H1.
Qed.

Lemma plotkin_cbv_is_intuitionistic:
  forall e b,
  cbv_cps e b ->
  forall g,
  item linear g 0 ->
  (forall k, free k e -> item cartesian g (S k)) ->
  intuitionistic g b.
Proof.
  induction 1; intros.
  (* Case: bound. *)
  - (* For variables, the CBV translation will return the value. *)
    apply intuitionistic_ret.
    + assumption.
    + repeat constructor.
      apply H0.
      now inversion 1.
  (* Case: abstraction. *)
  - (* Abstractions have a single variable in the lambda calculus, which will be
       followed by the current continuation in Plotkin's translation. So declare
       a function and immediately return it. *)
    eapply intuitionistic_fun with (ts := [_]).
    + reflexivity.
    + apply intuitionistic_ret.
      * now constructor.
      * repeat constructor.
    + simpl.
      (* Proceed by induction. *)
      apply IHcbv_cps; intros.
      * constructor.
      * dependent destruction H0.
        constructor; simpl.
        now apply technical1 with t e.
  (* Case: application. *)
  - (* For CBV, we execute the left-hand side, then execute the right-hand
       side, then apply the function properly. Sure. *)
    apply intuitionistic_con; simpl.
    + apply IHcbv_cps1; auto with cps; intros.
      dependent destruction H1.
      constructor; simpl.
      now apply technical2 with f x.
    + apply intuitionistic_con; simpl.
      * apply IHcbv_cps2; auto with cps; intros.
        dependent destruction H1.
        constructor; simpl.
        now apply technical3 with f x.
      * now apply anchor_is_intuitionistic.
Qed.

Theorem cbv_program_is_intuitionistic:
  forall e,
  closed e ->
  forall b,
  cbv_cps e b ->
  intuitionistic [linear] b.
Proof.
  intros.
  apply plotkin_cbv_is_intuitionistic with e; intros.
  - assumption.
  - constructor.
  - exfalso.
    apply H1.
    apply H.
Qed.

Require Import Local.Lambda.PlotkinCBN.

Lemma plotkin_cbn_is_intuitionistic:
  forall e b,
  cbn_cps e b ->
  forall g,
  item linear g 0 ->
  (forall k, free k e -> item cartesian g (S k)) ->
  intuitionistic g b.
Proof.
  induction 1; intros.
  (* Case: bound. *)
  - (* For variables, the CBN translation will force the value. *)
    apply intuitionistic_app.
    + assumption.
    + apply H0.
      now inversion 1.
    + constructor.
  (* Case: abstraction. *)
  - (* Abstraction for the CBN case is exactly the same as in the CBV one. *)
    eapply intuitionistic_fun with (ts := [_]).
    + reflexivity.
    + apply intuitionistic_ret.
      * now constructor.
      * repeat constructor.
    + simpl.
      (* Proceed by induction. *)
      apply IHcbn_cps; intros.
      * constructor.
      * dependent destruction H0.
        constructor; simpl.
        now apply technical1 with t e.
  (* Case: application. *)
  - (* Things a little bit different in here from CBV; we do one continuation,
       then we do a thunk declaration, and we apply the anchor. *)
    apply intuitionistic_con; simpl.
    + apply IHcbn_cps1; auto with cps; intros.
      dependent destruction H1.
      constructor; simpl.
      now apply technical2 with f x.
    + (* Here the anchor is on the left. *)
      eapply intuitionistic_fun with (ts := []); simpl.
      * reflexivity.
      * now apply anchor_is_intuitionistic.
      * apply IHcbn_cps2; auto with cps; intros.
        dependent destruction H1.
        constructor; simpl.
        (* The third technicall lemma requires a tiny tweak in here too, since
           now the thunk can't proceed with older continuations. *)
        apply technical3 with f x; auto.
        intros j ?; constructor.
        apply item_consume_cartesian_stable.
        specialize (H2 _ H1).
        now dependent destruction H2.
Qed.

Theorem cbn_program_is_intuitionistic:
  forall e,
  closed e ->
  forall b,
  cbn_cps e b ->
  intuitionistic [linear] b.
Proof.
  intros.
  apply plotkin_cbn_is_intuitionistic with e; intros.
  - assumption.
  - constructor.
  - exfalso.
    apply H1.
    apply H.
Qed.
