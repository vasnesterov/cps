(******************************************************************************)
(*   Copyright (c) 2019--2025 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import Arith.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Substitution.
Require Import Local.Syntax.
Require Import Local.Context.
(* TODO: remove this one. *)
Require Import Local.Equational.
Require Import Local.Reduction.
Require Import Local.Metatheory.
Require Import Local.Observational.
Require Import Local.Conservation.
(* TODO: will we need this one...? *)
Require Import Local.Structural.
Require Import Local.Shrinking.
Require Import Local.TypeSystem.
Require Import Local.Normalization.
(* Require Export Local.Lambda.Calculus. *)

Import ListNotations.

(* -------------------------------------------------------------------------- *)
(* S K E T C H ! TODO: if correct, move to somewhere else, please. I'm tired. *)
(* -------------------------------------------------------------------------- *)

Inductive essential: relation pseudoterm :=
  | essential_headjmp:
    forall h xs ts c,
    static h ->
    length xs = length ts ->
    essential (bind (h (jump #h xs)) ts c)
      (bind (h (apply_parameters xs 0 (lift (S #h) (length ts) c))) ts c)
  | essential_link:
    forall h xs ts c1 c2,
    static h ->
    length xs = length ts ->
    essential c1 c2 ->
    essential (bind (h (jump #h xs)) ts c1) (bind (h (jump #h xs)) ts c2)
  | essential_bind_left:
    LEFT essential.

Lemma essential_head:
  inclusion head essential.
Proof.
  induction 1.
  induction H0; simpl.
  - now constructor.
  - now apply essential_bind_left.
Qed.

Inductive essential_subterm: relation pseudoterm :=
  | essential_subterm_head:
    forall h xs ts b,
    static h ->
    length xs = length ts ->
    essential_subterm b (bind (h (jump #h xs)) ts b)
  | essential_subterm_copy:
    forall h b c ts xs k y,
    static h ->
    length xs = length ts ->
    head b y ->
    c = apply_parameters xs k (lift (S #h) (length ts) y) ->
    essential_subterm b (bind (h c) ts b).

Lemma static_context_lift:
  forall h,
  static h ->
  forall i k,
  static (context_lift i k h).
Proof.
  induction 1; simpl; intros.
  - constructor.
  - now constructor.
Qed.

Lemma static_context_subst:
  forall h,
  static h ->
  forall y k,
  static (context_subst y k h).
Proof.
  induction 1; simpl; intros.
  - constructor.
  - now constructor.
Qed.

Lemma head_longjmp_helper:
  forall h r xs ts c n a b ts' c',
  static h ->
  static r ->
  length xs = length ts ->
  n = #h ->
  a = jump n xs ->
  b = apply_parameters xs 0 (lift (S n) (length ts) c) ->
  ts' = ts ->
  c' = c ->
  head (r (bind (h a) ts c)) (r (bind (h b) ts' c')).
Proof.
  intros; subst.
  now apply head_longjmp.
Qed.

Lemma head_lift:
  forall b c,
  head b c ->
  forall i k,
  head (lift i k b) (lift i k c).
Proof.
  induction 1; intros.
  do 2 rewrite context_lift_is_sound.
  do 2 rewrite lift_distributes_over_bind.
  do 2 rewrite context_lift_is_sound.
  rewrite lift_distributes_over_jump.
  rewrite lift_bound_lt by lia.
  rewrite lift_distributes_over_apply_parameters.
  eapply head_longjmp_helper with (xs := map _ xs).
  - now apply static_context_lift.
  - now apply static_context_lift.
  - rewrite map_length.
    rewrite traverse_list_length.
    assumption.
  - symmetry.
    apply context_lift_bvars.
  - reflexivity.
  - f_equal.
    symmetry.
    rewrite traverse_list_length.
    rewrite lift_lift_permutation by lia.
    f_equal; lia.
  - reflexivity.
  - reflexivity.
Qed.

Lemma head_subst:
  forall b c,
  head b c ->
  forall y k,
  head (subst y k b) (subst y k c).
Proof.
  induction 1; intros.
  do 2 rewrite context_subst_is_sound.
  do 2 rewrite subst_distributes_over_bind.
  do 2 rewrite context_subst_is_sound.
  rewrite subst_distributes_over_jump.
  rewrite subst_bound_lt by lia.
  rewrite subst_distributes_over_apply_parameters.
  eapply head_longjmp_helper with (xs := map _ xs).
  - now apply static_context_subst.
  - now apply static_context_subst.
  - rewrite map_length.
    rewrite traverse_list_length.
    assumption.
  - symmetry.
    apply context_subst_bvars.
  - reflexivity.
  - f_equal.
    symmetry.
    rewrite traverse_list_length.
    rewrite lift_and_subst_commute by lia.
    f_equal; lia.
  - reflexivity.
  - reflexivity.
Qed.

Lemma head_apply_parameters:
  forall b c,
  head b c ->
  forall xs k,
  head (apply_parameters xs k b) (apply_parameters xs k c).
Proof.
  induction xs; simpl; intros.
  - now repeat rewrite apply_parameters_nil.
  - repeat rewrite apply_parameters_cons.
    apply head_subst.
    apply IHxs.
Qed.

Lemma head_static_context:
  forall h,
  static h ->
  forall b c,
  head b c ->
  head (h b) (h c).
Proof.
  induction 1; simpl; intros.
  - assumption.
  - apply head_bind_left.
    now apply IHstatic.
Qed.

Lemma sn_head_essential_subterm:
  forall b c,
  essential_subterm b c ->
  SN head c ->
  SN head b.
Proof.
  intros.
  (* Since we gotta move an essential subterm b into the head of c, which might
     do some substitution and unlock some extra steps, we split this into two
     steps. Notice that due to the nature of substitution, head steps that will
     happen in b have to happen at c as well, all of them, so b has a subset of
     head redexes from c, which we can always do by a bisimulation. *)
  induction H0 using SN_ind.
  constructor; intros.
  fold (SN head); unfold transp in H1.
  destruct H; subst.
  - (* Step 1: get a smaller reduction length. *)
    eapply H2.
    + eapply t_trans.
      * apply t_step.
        apply head_longjmp with (r := context_hole) (h := h); auto with cps.
      * simpl.
        apply t_step.
        apply head_bind_left.
        apply head_static_context; auto.
        apply head_apply_parameters.
        apply head_lift.
        eassumption.
    + econstructor; eauto.
    + assumption.
  - (* Clearly, as head reduction is deterministic although I didn't prove this
       annoying lemma yet... *)
    assert (y0 = y) by (eapply head_is_a_function; eauto); subst.
    (* Step 2: keep a bisimulation to show that we'll match a prefix of the now
       new head. *)
    clear H2.
    assert (SN head (apply_parameters xs k (lift (S #h) (length ts) y))).
    + apply SN_preimage with (fun c => bind (h c) ts b); intros.
      * apply head_bind_left.
        now apply head_static_context.
      * assumption.
    + apply SN_preimage with (fun c => apply_parameters xs k
        (lift (S #h) (length ts) c)); intros.
      * apply head_apply_parameters.
        now apply head_lift.
      * assumption.
Qed.

Lemma essential_headjmp_helper:
  forall h xs ts c n a b ts' c',
  static h ->
  length xs = length ts ->
  n = #h ->
  a = jump n xs ->
  b = apply_parameters xs 0 (lift (S n) (length ts) c) ->
  ts' = ts ->
  c' = c ->
  essential (bind (h a) ts c) (bind (h b) ts' c').
Proof.
  intros; subst.
  now apply essential_headjmp.
Qed.

Lemma essential_link_helper:
  forall h xs ts c1 c2 n a,
  static h ->
  length xs = length ts ->
  essential c1 c2 ->
  n = #h ->
  a = jump n xs ->
  essential (bind (h a) ts c1) (bind (h a) ts c2).
Proof.
  intros; subst.
  now apply essential_link.
Qed.

Lemma essential_headjmp_helper2:
  forall h ts c n xs u v,
  static h ->
  length xs = length ts ->
  n = #h ->
  u = h (jump n xs) ->
  v = h (apply_parameters xs 0 (lift (S n) (length ts) c)) ->
  essential (bind u ts c) (bind v ts c).
Proof.
  intros; subst.
  now apply essential_headjmp.
Qed.

Lemma essential_link_helper2:
  forall h ts c1 c2 n xs u,
  static h ->
  length xs = length ts ->
  essential c1 c2 ->
  n = #h ->
  u = h (jump n xs) ->
  essential (bind u ts c1) (bind u ts c2).
Proof.
  intros; subst.
  now apply essential_link.
Qed.

Lemma essential_static_context:
  forall h,
  static h ->
  forall b c,
  essential b c ->
  essential (h b) (h c).
Proof.
  induction 1; simpl; intros.
  - assumption.
  - apply essential_bind_left.
    now apply IHstatic.
Qed.

Lemma essential_lift:
  forall b c,
  essential b c ->
  forall i k,
  essential (lift i k b) (lift i k c).
Proof.
  induction 1; intros.
  (* Case: essential_headjmp. *)
  - do 2 rewrite lift_distributes_over_bind.
    do 2 rewrite context_lift_is_sound.
    rewrite lift_distributes_over_jump.
    rewrite lift_bound_lt by lia.
    rewrite lift_distributes_over_apply_parameters.
    eapply essential_headjmp_helper with (xs := map _ xs).
    + now apply static_context_lift.
    + rewrite map_length.
      rewrite traverse_list_length.
      assumption.
    + symmetry.
      apply context_lift_bvars.
    + reflexivity.
    + f_equal.
      symmetry.
      rewrite traverse_list_length.
      rewrite lift_lift_permutation by lia.
      f_equal; lia.
    + reflexivity.
    + reflexivity.
  (* Case: essential_link. *)
  - do 2 rewrite lift_distributes_over_bind.
    rewrite context_lift_is_sound.
    rewrite lift_distributes_over_jump.
    rewrite lift_bound_lt by lia.
    eapply essential_link_helper with (xs := map _ xs).
    + now apply static_context_lift.
    + rewrite map_length.
      rewrite traverse_list_length.
      assumption.
    + apply IHessential.
    + symmetry.
      apply context_lift_bvars.
    + reflexivity.
  (* Case: essential_bind_left. *)
  - do 2 rewrite lift_distributes_over_bind.
    apply essential_bind_left.
    apply IHessential.
Qed.

Lemma essential_subst:
  forall b c,
  essential b c ->
  forall y k,
  essential (subst y k b) (subst y k c).
Proof.
  induction 1; intros.
  (* Case: essential_headjmp. *)
  - do 2 rewrite subst_distributes_over_bind.
    do 2 rewrite context_subst_is_sound.
    rewrite subst_distributes_over_jump.
    rewrite subst_bound_lt by lia.
    rewrite subst_distributes_over_apply_parameters.
    eapply essential_headjmp_helper with (xs := map _ xs).
    + now apply static_context_subst.
    + rewrite map_length.
      rewrite traverse_list_length.
      assumption.
    + symmetry.
      apply context_subst_bvars.
    + reflexivity.
    + f_equal.
      symmetry.
      rewrite traverse_list_length.
      rewrite lift_and_subst_commute by lia.
      f_equal; lia.
    + reflexivity.
    + reflexivity.
  (* Case: essential_link. *)
  - do 2 rewrite subst_distributes_over_bind.
    rewrite context_subst_is_sound.
    rewrite subst_distributes_over_jump.
    rewrite subst_bound_lt by lia.
    eapply essential_link_helper with (xs := map _ xs).
    + now apply static_context_subst.
    + rewrite map_length.
      rewrite traverse_list_length.
      assumption.
    + apply IHessential.
    + symmetry.
      apply context_subst_bvars.
    + reflexivity.
  (* Case: essential_bind_left. *)
  - do 2 rewrite subst_distributes_over_bind.
    apply essential_bind_left.
    apply IHessential.
Qed.

Lemma essential_apply_parameters:
  forall b c,
  essential b c ->
  forall xs k,
  essential (apply_parameters xs k b) (apply_parameters xs k c).
Proof.
  induction xs; simpl; intros.
  - now repeat rewrite apply_parameters_nil.
  - repeat rewrite apply_parameters_cons.
    apply essential_subst.
    apply IHxs.
Qed.

(* If a static context, applied to a bind, results in a term which is a static
   context applied to a jump, then the jump has to be inside of the left hand
   side of the bind, and the outer context has to go through it. *)

Lemma static_context_bind_decomposition:
  forall r,
  static r ->
  forall X us d g n ys,
  static g ->
  r (bind X us d) = g (jump n ys) ->
  exists2 g',
  static g' &
  g = compose_context r (context_left g' us d) /\ X = g' (jump n ys).
Proof.
  intros r Hr.
  induction Hr; simpl; intros X us d g n ys Hg Heq.
  - dependent destruction Hg; simpl in Heq.
    + discriminate.
    + dependent destruction Heq.
      exists h; auto.
  - dependent destruction Hg; simpl in Heq.
    + discriminate.
    + dependent destruction Heq.
      edestruct IHHr as (g', ?, (?, ?)); eauto.
      exists g'; auto.
      split; auto.
      now f_equal.
Qed.

(* Every essential step happens at the head position of a term: it either fires
   the head redex, or it recurses into the continuation which is about to be
   copied by the head redex. *)

Lemma essential_decomposition:
  forall u z,
  essential u z ->
  exists r h xs ts c,
  static r /\ static h /\ length xs = length ts /\
  u = r (bind (h (jump #h xs)) ts c) /\
  (z = r (bind (h (apply_parameters xs 0 (lift (S #h) (length ts) c))) ts c) \/
   exists2 c', essential c c' &
     z = r (bind (h (jump #h xs)) ts c')).
Proof.
  induction 1.
  - exists context_hole, h, xs, ts, c.
    repeat split; auto with cps.
  - exists context_hole, h, xs, ts, c1.
    repeat split; auto with cps.
    right.
    exists c2; auto.
  - destruct IHessential as (r, (h, (xs, (ts', (c', (?, (?, (?, (?, ?))))))))).
    exists (context_left r ts c), h, xs, ts', c'.
    repeat split; auto with cps.
    + simpl; f_equal.
      assumption.
    + destruct H4.
      * left; simpl; f_equal.
        assumption.
      * destruct H4 as (c'', ?, ?).
        right; exists c''; auto.
        simpl; f_equal.
        assumption.
Qed.

(* An essential step performed in a term of the form [r (bind X us d)], where
   [r] is static, either happens exactly at the highlighted bind (in which case
   it either fires its jump or recurses into [d]), or else it is completely
   independent of the continuation [d], in which case the very same step may be
   performed for any other continuation. *)

Lemma essential_bind_right_mirror:
  forall r,
  static r ->
  forall X us d z,
  essential (r (bind X us d)) z ->
  (exists g ys,
     static g /\ length ys = length us /\ X = g (jump #g ys) /\
     (z = r (bind (g (apply_parameters ys 0
        (lift (S #g) (length us) d))) us d) \/
      exists2 d', essential d d' & z = r (bind (g (jump #g ys)) us d')))
  \/
  (exists r' X',
     static r' /\ z = r' (bind X' us d) /\
     forall e, essential (r (bind X us e)) (r' (bind X' us e))).
Proof.
  intros r Hr.
  induction Hr as [| r0 ts0 c0 Hr0 IH ]; simpl; intros X us d z Hz.
  (* Case: the context is empty. *)
  - dependent destruction Hz.
    + left.
      exists h, xs.
      repeat split; auto.
    + left.
      exists h, xs.
      repeat split; auto.
      right.
      exists c2; auto.
    + right.
      exists context_hole, b2.
      repeat split; auto with cps.
      intros e.
      now apply essential_bind_left.
  (* Case: the context has one more bind. *)
  - dependent destruction Hz.
    (* Subcase: a jump was fired above our bind. *)
    + edestruct static_context_bind_decomposition with (r := r0) (g := h)
        as (g', ?, (?, ?)); eauto.
      right.
      exists (context_left r0 ts0 c0), (g' (apply_parameters xs 0
        (lift (S #h) (length ts0) c0))).
      repeat split; auto with cps.
      * subst; simpl.
        now rewrite compose_context_is_sound.
      * intros e.
        simpl.
        apply essential_headjmp_helper2 with (n := #h) (xs := xs)
          (h := compose_context r0 (context_left g' us e)).
        (* Obligations for the helper. *)
        -- apply static_compose_context; auto with cps.
        -- assumption.
        -- rewrite compose_context_bvars; simpl.
           subst h; rewrite compose_context_bvars; simpl.
           reflexivity.
        -- rewrite compose_context_is_sound; simpl.
           now subst X.
        -- rewrite compose_context_is_sound; simpl.
           reflexivity.
    (* Subcase: a link was made above our bind. *)
    + edestruct static_context_bind_decomposition with (r := r0) (g := h)
        as (g', ?, (?, ?)); eauto.
      right.
      exists (context_left r0 ts0 c2), X.
      repeat split.
      * auto with cps.
      * simpl; now f_equal.
      * intros e.
        simpl.
        apply essential_link_helper2 with (n := #h) (xs := xs)
          (h := compose_context r0 (context_left g' us e)).
        -- apply static_compose_context; auto with cps.
        -- assumption.
        -- assumption.
        -- rewrite compose_context_bvars; simpl.
           subst h; rewrite compose_context_bvars; simpl.
           reflexivity.
        -- rewrite compose_context_is_sound; simpl.
           now subst X.
    (* Subcase: the step was performed further down. *)
    + edestruct IH as [ (g, (ys, (?, (?, (?, ?))))) | (r', (X', (?, (?, ?)))) ];
        eauto.
      * left.
        exists g, ys.
        repeat split; auto.
        destruct H2.
        -- left; simpl.
           now f_equal.
        -- destruct H2 as (d', ?, ?).
           right; exists d'; auto.
           simpl; now f_equal.
      * right.
        exists (context_left r' ts0 c0), X'.
        repeat split; auto with cps.
        -- simpl; now f_equal.
        -- intros e; simpl.
           now apply essential_bind_left.
Qed.

Lemma rt_essential_map:
  forall f: pseudoterm -> pseudoterm,
  (forall a b, essential a b -> essential (f a) (f b)) ->
  forall a b,
  rt(essential) a b ->
  rt(essential) (f a) (f b).
Proof.
  induction 2.
  - apply rt_step; auto.
  - apply rt_refl.
  - now apply rt_trans with (f y).
Qed.

Lemma t_essential_map:
  forall f: pseudoterm -> pseudoterm,
  (forall a b, essential a b -> essential (f a) (f b)) ->
  forall a b,
  t(essential) a b ->
  t(essential) (f a) (f b).
Proof.
  induction 2.
  - apply t_step; auto.
  - now apply t_trans with (f y).
Qed.

(* Reducing the continuation which is about to be copied is a congruence for
   the copy which appears inside of the static spine. *)

Lemma essential_copy_congruence:
  forall r,
  static r ->
  forall g,
  static g ->
  forall ys us c a b,
  essential a b ->
  essential
    (r (bind (g (apply_parameters ys 0 (lift (S #g) (length us) a))) us c))
    (r (bind (g (apply_parameters ys 0 (lift (S #g) (length us) b))) us c)).
Proof.
  intros.
  apply essential_static_context; auto.
  apply essential_bind_left.
  apply essential_static_context; auto.
  apply essential_apply_parameters.
  now apply essential_lift.
Qed.

Lemma essential_link_congruence:
  forall r,
  static r ->
  forall g,
  static g ->
  forall ys us a b,
  length ys = length us ->
  essential a b ->
  essential (r (bind (g (jump #g ys)) us a)) (r (bind (g (jump #g ys)) us b)).
Proof.
  intros.
  apply essential_static_context; auto.
  now apply essential_link.
Qed.

Lemma t_rt_essential_trans:
  forall b c,
  rt(essential) b c ->
  forall a,
  t(essential) a b ->
  t(essential) a c.
Proof.
  induction 1; intros.
  - apply t_trans with x; auto.
    now apply t_step.
  - assumption.
  - apply IHclos_refl_trans2.
    now apply IHclos_refl_trans1.
Qed.

(* Essential strong normalization is preserved when we replace the continuation
   of a bind, anywhere along the static spine, by an essential reduct of it.
   Notice that the essential relation itself has no congruence rule for the
   right hand side of a bind, so this can't be derived from the congruence. *)

Lemma sn_essential_bind_right:
  forall b,
  SN essential b ->
  forall r X us c1,
  static r ->
  b = r (bind X us c1) ->
  forall c2,
  rt(essential) c1 c2 ->
  SN essential (r (bind X us c2)).
Proof.
  intros b Hb.
  induction Hb using SN_ind.
  intros r X us c1 Hr Heq c2 Hc.
  subst.
  constructor; intros z Hz.
  fold (SN essential); unfold transp in Hz.
  edestruct essential_bind_right_mirror with (r := r) (X := X) (us := us)
    (d := c2) (z := z) as
    [ (g, (ys, (Hg, (Hys, (HX, Hcase))))) | (r', (X', (Hr', (Hz', Hstep)))) ];
    auto.
  (* Case: the step happened exactly at our bind. *)
  - subst X.
    destruct Hcase as [ ? | (c3, ?, ?) ]; subst z.
    (* Subcase: the jump was fired, copying the continuation. *)
    + apply H2 with (y := r (bind (g (apply_parameters ys 0
        (lift (S #g) (length us) c2))) us c1))
        (r := r) (X := g (apply_parameters ys 0
        (lift (S #g) (length us) c2))) (us := us) (c1 := c1) (c2 := c2).
      * apply t_rt_essential_trans with (r (bind (g (apply_parameters ys 0
          (lift (S #g) (length us) c1))) us c1)).
        -- apply rt_essential_map with (f := fun c =>
             r (bind (g (apply_parameters ys 0
               (lift (S #g) (length us) c))) us c1)); auto.
           intros.
           now apply essential_copy_congruence.
        -- apply t_step.
           apply essential_static_context; auto.
           now apply essential_headjmp.
      * assumption.
      * reflexivity.
      * assumption.
    (* Subcase: the step recursed into the continuation. *)
    + apply H2 with (y := r (bind (g (jump #g ys)) us c3))
        (r := r) (X := g (jump #g ys)) (us := us) (c1 := c3) (c2 := c3).
      * apply t_essential_map with (f := fun c =>
          r (bind (g (jump #g ys)) us c)).
        -- intros.
           now apply essential_link_congruence.
        -- apply clos_rt_t with c2.
           ++ assumption.
           ++ now apply t_step.
      * assumption.
      * reflexivity.
      * apply rt_refl.
  (* Case: the step is independent of the continuation. *)
  - subst z.
    apply H2 with (y := r' (bind X' us c1)) (r := r') (X := X') (us := us)
      (c1 := c1) (c2 := c2).
    + apply t_step.
      apply Hstep.
    + assumption.
    + reflexivity.
    + assumption.
Qed.

Lemma sn_essential_step:
  forall a b,
  SN essential a ->
  essential a b ->
  SN essential b.
Proof.
  intros a b ? ?.
  destruct H.
  now apply H.
Qed.

Lemma sn_essential_rt:
  forall a b,
  rt(essential) a b ->
  SN essential a ->
  SN essential b.
Proof.
  induction 1; intros; auto.
  now apply sn_essential_step with x.
Qed.

(* Local copies of two unicity results about contexts; these are also proved in
   the Reduction module, but we keep local copies here so that this file does
   not depend on a rebuilt interface for them. *)

Lemma static_context_jump_unicity:
  forall h,
  static h ->
  forall r,
  static r ->
  forall f g xs ys,
  h (jump f xs) = r (jump g ys) ->
  h = r /\ f = g /\ xs = ys.
Proof.
  induction 1; intros.
  - dependent destruction H; simpl in H0.
    + dependent destruction H0; auto.
    + discriminate.
  - dependent destruction H0; simpl in H1.
    + discriminate.
    + dependent destruction H1.
      destruct IHstatic with h0 f g xs ys as (?H, (?H, ?H)); auto.
      subst; auto.
Qed.

Lemma compose_context_left_unicity:
  forall r s h ts c h' ts' c',
  compose_context r (context_left h ts c) =
    compose_context s (context_left h' ts' c') ->
  #h = #h' ->
  r = s /\ h = h' /\ ts = ts' /\ c = c'.
Proof.
  induction r; destruct s; simpl; intros; try discriminate.
  - dependent destruction H; auto.
  - dependent destruction H.
    rewrite compose_context_bvars in H0; simpl in H0; lia.
  - dependent destruction H.
    rewrite compose_context_bvars in H0; simpl in H0; lia.
  - dependent destruction H.
    destruct IHr with s h ts1 c1 h' ts' c' as (?H, (?H, (?H, ?H))); auto.
    subst; auto.
  - dependent destruction H.
    destruct IHr with s h ts1 c h' ts' c' as (?H, (?H, (?H, ?H))); auto.
    subst; auto.
Qed.

(* As head reduction is deterministic, and every essential step is performed at
   the head redex of a term, there's a single position where an essential step
   may happen; so the following inversion principle is complete. *)

Lemma essential_static_bind_jump_inversion:
  forall r g ys us c,
  static r ->
  static g ->
  length ys = length us ->
  forall z,
  essential (r (bind (g (jump #g ys)) us c)) z ->
  z = r (bind (g (apply_parameters ys 0 (lift (S #g) (length us) c))) us c) \/
  exists2 c', essential c c' & z = r (bind (g (jump #g ys)) us c').
Proof.
  intros until 3; intros z Hz.
  apply essential_decomposition in Hz as
    (r', (g', (xs', (ts', (c', (Hr', (Hg', (Hlen', (Heq, Hcase))))))))).
  assert (compose_context r (context_left g us c) (jump #g ys) =
    compose_context r' (context_left g' ts' c') (jump #g' xs')) as Heq2.
  { do 2 rewrite compose_context_is_sound; simpl.
    exact Heq. }
  destruct static_context_jump_unicity with
    (compose_context r (context_left g us c))
    (compose_context r' (context_left g' ts' c'))
    (bound #g) (bound #g') ys xs' as (Ha, (Hb, Hc)).
  - apply static_compose_context; auto with cps.
  - apply static_compose_context; auto with cps.
  - exact Heq2.
  - dependent destruction Hb.
    destruct compose_context_left_unicity with r r' g us c g' ts' c'
      as (?, (?, (?, ?))); auto.
    subst.
    assumption.
Qed.

(* If the copy which the head redex would make is essentially normalizing, and
   so is the continuation which is about to be copied, then the term itself is
   essentially normalizing. *)

Lemma sn_essential_spine:
  forall c,
  SN essential c ->
  forall r g ys us c0,
  static r ->
  static g ->
  length ys = length us ->
  rt(essential) c0 c ->
  SN essential (r (bind (g (apply_parameters ys 0
    (lift (S #g) (length us) c0))) us c0)) ->
  SN essential (r (bind (g (jump #g ys)) us c)).
Proof.
  intros c Hc.
  induction Hc using SN_ind.
  intros r g ys us c0 Hr Hg Hys Hc0 Hsn.
  constructor; intros z Hz.
  fold (SN essential); unfold transp in Hz.
  apply essential_static_bind_jump_inversion in Hz as [ ? | (c', ?, ?) ]; auto.
  (* Case: the head redex was fired. *)
  - subst z.
    apply sn_essential_bind_right with
      (b := r (bind (g (apply_parameters ys 0
        (lift (S #g) (length us) x))) us c0))
      (r := r) (X := g (apply_parameters ys 0
        (lift (S #g) (length us) x))) (us := us) (c1 := c0) (c2 := x); auto.
    apply sn_essential_rt with (r (bind (g (apply_parameters ys 0
      (lift (S #g) (length us) c0))) us c0)); auto.
    apply rt_essential_map with (f := fun d =>
      r (bind (g (apply_parameters ys 0
        (lift (S #g) (length us) d))) us c0)); auto.
    intros.
    now apply essential_copy_congruence.
  (* Case: we recursed into the continuation. *)
  - subst z.
    apply H2 with (y := c') (r := r) (g := g) (ys := ys) (us := us)
      (c0 := c0); auto.
    + now apply t_step.
    + apply rt_trans with x; auto.
      now apply rt_step.
Qed.

Lemma sn_essential_sn_head:
  forall b,
  SN head b ->
  SN essential b.
Proof.
  intros.
  induction H using SN_ind.
  constructor; intros.
  fold (SN essential); unfold transp in H0.
  (* Any essential step is performed at the head redex, so we may split the
     term into the static spine leading to the jump and the continuation which
     is about to be copied into it. *)
  assert (H1 := H0).
  apply essential_decomposition in H1 as
    (r, (g, (ys, (us, (c, (Hr, (Hg, (Hys, (Heq, _))))))))).
  subst x.
  (* By the inductive hypothesis, firing the head redex leads to a term which
     is essentially strongly normalizing. *)
  assert (SN essential (r (bind (g (apply_parameters ys 0
    (lift (S #g) (length us) c))) us c))) as Hsn.
  - apply H2.
    apply t_step.
    now apply head_longjmp.
  - apply sn_essential_step with (r (bind (g (jump #g ys)) us c)).
    + apply sn_essential_spine with (c0 := c); auto.
      (* The continuation is a subterm of the copy, so it is normalizing. *)
      * apply SN_preimage with (f := fun d =>
          r (bind (g (apply_parameters ys 0
            (lift (S #g) (length us) d))) us c)); auto.
        intros.
        now apply essential_copy_congruence.
      * apply rt_refl.
    + assumption.
Qed.

Require Export Local.Lambda.Calculus.

(* -------------------------------------------------------------------------- *)
(* -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- -- *)
(* -------------------------------------------------------------------------- *)

Include Lambda.Calculus.
Module CPS := Local.Syntax.

Inductive cbv: relation term :=
  | cbv_betav:
    forall t b x,
    value x ->
    cbv
      (application (abstraction t b) x)
      (subst x 0 b)
  | cbv_app1:
    forall f1 f2 x,
    cbv f1 f2 ->
    cbv (application f1 x) (application f2 x)
  | cbv_app2:
    forall f x1 x2,
    value f ->
    cbv x1 x2 ->
    cbv (application f x1) (application f x2).

Local Hint Constructors cbv: cps.

Lemma full_cbv:
  inclusion cbv full.
Proof.
  induction 1.
  - constructor.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma cbv_implies_nonvalue:
  forall a b,
  cbv a b -> ~value a.
Proof.
  induction 1; inversion 1.
Qed.

Lemma cbv_is_a_function:
  forall a b1,
  cbv a b1 ->
  forall b2,
  cbv a b2 -> b1 = b2.
Proof.
  induction 1; intros.
  - dependent destruction H0.
    + reflexivity.
    + exfalso.
      inversion H0.
    + exfalso.
      apply cbv_implies_nonvalue with x x2; auto.
  - dependent destruction H0.
    + exfalso.
      apply cbv_implies_nonvalue in H.
      auto with cps.
    + f_equal; auto.
    + exfalso.
      apply cbv_implies_nonvalue in H.
      auto with cps.
  - dependent destruction H1.
    + exfalso.
      apply cbv_implies_nonvalue in H0.
      auto with cps.
    + exfalso.
      apply cbv_implies_nonvalue in H1.
      auto with cps.
    + f_equal; auto.
Qed.

Lemma cbv_is_decidable:
  forall e,
  { normal cbv e } + { exists f, cbv e f }.
Proof.
  induction e; simpl.
  - left.
    inversion 1.
  - left.
    inversion 1.
  - destruct e1.
    + clear IHe1.
      destruct IHe2.
      * left.
        (* TODO: damn OCD... *)
        inversion_clear 1; [ easy | firstorder ].
      * right.
        destruct e as (x, ?).
        exists (application n x).
        constructor 3; auto.
        constructor.
    + destruct value_dec with e2.
      * right; eexists.
        now constructor.
      * destruct IHe2.
        (* TODO: refactor me, please? *)
        left.
        inversion_clear 1.
        contradiction.
        inversion H0.
        firstorder.
        right.
        destruct e as (x, ?).
        eexists.
        constructor 3.
        constructor.
        eassumption.
    + destruct IHe1.
      * left; intros x ?.
        dependent destruction H.
        (* TODO: refactor... *)
        firstorder.
        inversion H.
      * right.
        destruct e as (x, ?).
        eexists; eauto with cps.
Qed.

(* TODO: is this true? Cause the term might be stuck! *)

Lemma closed_normal_cbv_implies_value:
  forall e,
  closed e ->
  normal cbv e ->
  value e.
Proof.
  intros.
  destruct value_dec with e as [ ?H | ?H ].
  - assumption.
  - exfalso.
    induction e.
    + apply H1.
      constructor.
    + apply H1.
      constructor.
    + clear H1.
      destruct e1.
      * specialize (H n).
        dependent destruction H.
        dependent destruction H.
        contradiction.
      * eapply H0.
        constructor.
        destruct value_dec with e2 as [ ?H | ?H ]; auto.
        exfalso.
        apply IHe2.
        (* TODO: refactor me, please... *)
        intros n.
        specialize (H n).
        now dependent destruction H.
        intros x ?.
        eapply H0.
        constructor 3; eauto.
        constructor.
        assumption.
      * apply IHe1.
        (* TODO: refactor... *)
        intro.
        specialize (H n).
        dependent destruction H.
        assumption.
        intros x ?.
        eapply H0.
        constructor.
        eassumption.
        inversion 1.
Qed.

(* TODO: fix typing on the following! *)

Local Notation VAR n :=
  (* [x] = k<x> *)
  (jump 0 [CPS.bound (S n)]).

Local Notation ABS b t1 t2 :=
  (* [\x.e] = k<f> { f<x, k> = [e] } *)
  (bind (jump 1 [CPS.bound 0]) [t1; t2] b).

Local Notation APP b c t1 t2 :=
  (* [e f] = [e] { k<f> = [f] { k<v> = f<v, k> } } *)
  (bind b [t1] (bind c [t2] (jump 1 [CPS.bound 2; CPS.bound 0]))).

(* TODO: these lifts should be moved from source to target! *)

Inductive cbv_cps: term -> pseudoterm -> Prop :=
  | cbv_cps_bound:
    forall n: nat,
    cbv_cps n (VAR n)
  | cbv_cps_abstraction:
    forall t e b,
    cbv_cps (lift 1 1 e) b ->
    cbv_cps (abstraction t e) (ABS b void void)
  | cbv_cps_application:
    forall f x b c,
    cbv_cps (lift 1 0 f) b ->
    cbv_cps (lift 2 0 x) c ->
    cbv_cps (application f x) (APP b c void void).

Local Hint Constructors cbv_cps: cps.

Lemma cbv_cps_is_a_function:
  forall e c1,
  cbv_cps e c1 ->
  forall c2,
  cbv_cps e c2 -> c1 = c2.
Proof.
  induction 1; intros.
  - dependent destruction H; auto.
  - dependent destruction H0.
    f_equal; auto.
  - dependent destruction H1.
    f_equal; auto.
    f_equal; auto.
Qed.

Local Hint Resolve cbv_cps_is_a_function: cps.

Lemma cbv_cps_lift:
  forall e c,
  cbv_cps e c ->
  forall i k,
  cbv_cps (lift i k e) (lift i (S k) c).
Proof.
  induction 1; intros.
  - destruct (le_gt_dec k n).
    + sigma; constructor.
    + sigma; constructor.
  - rewrite lift_distributes_over_bind.
    rewrite lift_distributes_over_jump; simpl.
    rewrite lift_bound_lt; try lia.
    rewrite lift_bound_lt; try lia.
    replace (lift i k (abstraction t e)) with
      (abstraction t (lift i (S k) e)) by now sigma.
    constructor.
    rewrite lift_lift_permutation; try lia.
    replace (k + 2) with (2 + k); simpl; try lia.
    apply IHcbv_cps; lia.
  - rewrite lift_distributes_over_bind.
    rewrite lift_distributes_over_bind.
    rewrite lift_distributes_over_jump; simpl.
    rewrite lift_bound_lt; try lia.
    rewrite lift_bound_lt; try lia.
    rewrite lift_bound_lt; try lia.
    replace (lift i k (application f x)) with
      (application (lift i k f) (lift i k x)) by now sigma.
    constructor.
    + rewrite lift_lift_permutation; try lia.
      apply IHcbv_cps1; lia.
    + rewrite lift_lift_permutation; try lia.
      replace (k + 1) with (1 + k); try lia.
      apply IHcbv_cps2; lia.
Qed.

Local Hint Resolve cbv_cps_lift: cps.

Lemma cbv_cps_is_total:
  forall e,
  exists c,
  cbv_cps e c.
Proof.
  induction e.
  - eauto with cps.
  - destruct IHe as (c, ?).
    eauto with cps.
  - destruct IHe1 as (b, ?).
    destruct IHe2 as (c, ?).
    eauto with cps.
Qed.

Local Hint Resolve cbv_cps_is_total: cps.

Lemma cbv_cps_lift_inversion:
  forall i k e b,
  cbv_cps (lift i k e) b ->
  exists2 c,
  cbv_cps e c & b = lift i (S k) c.
Proof.
  intros.
  assert (exists c, cbv_cps e c) as (c, ?).
  - eauto with cps.
  - eauto with cps.
Qed.

Local Hint Resolve cbv_cps_lift_inversion: cps.

Lemma cbv_cps_not_free:
  forall e c,
  cbv_cps e c ->
  forall n,
  not_free n e <-> CPS.not_free (S n) c.
Proof.
  induction 1; split; intros.
  - dependent destruction H.
    rename n0 into m.
    constructor.
    + constructor; lia.
    + do 2 constructor; lia.
  - dependent destruction H.
    dependent destruction H0.
    dependent destruction H0.
    rename n0 into m.
    constructor; lia.
  - constructor; simpl.
    + constructor.
      * constructor; lia.
      * do 2 constructor; lia.
    + repeat constructor.
    + dependent destruction H0.
      apply IHcbv_cps; try lia.
      replace (S n) with (n + 1) in H0; try lia.
      apply not_free_lift with (k := 1) in H0.
      replace (n + 1 + 1) with (2 + n) in H0; try lia.
      assumption.
  - constructor.
    dependent destruction H0.
    simpl in H0_0.
    apply IHcbv_cps in H0_0; auto.
    replace (S (S n)) with (n + 1 + 1) in H0_0; try lia.
    apply not_free_lift in H0_0.
    replace (n + 1) with (1 + n) in H0_0; try lia.
    assumption.
  - dependent destruction H1.
    constructor; simpl.
    + apply IHcbv_cps1; auto.
      replace (S n) with (n + 1 + 0); try lia.
      apply not_free_lift.
      rewrite Nat.add_comm.
      assumption.
    + repeat constructor.
    + repeat (simpl; try constructor; try lia).
      simpl; eapply IHcbv_cps2; auto.
      replace (S (S n)) with (n + 2 + 0); try lia.
      apply not_free_lift.
      rewrite Nat.add_comm.
      assumption.
  - dependent destruction H1.
    dependent destruction H1_0.
    simpl in H2, H1_0_1, H1_0_2.
    constructor.
    + apply IHcbv_cps1 in H1_; auto.
      replace (S n) with (n + 1 + 0) in H1_; try lia.
      apply not_free_lift in H1_.
      rewrite Nat.add_comm in H1_.
      assumption.
    + apply IHcbv_cps2 in H1_0_1; auto.
      replace (S (S n)) with (n + 2 + 0) in H1_0_1; try lia.
      apply not_free_lift in H1_0_1.
      rewrite Nat.add_comm in H1_0_1.
      assumption.
Qed.

(* -------------------------------------------------------------------------- *)

(*
  Let's try to reason about simulation. The proof should follow in a similar way
  from the call-by-name one. Recall the call-by-value translation:

    1) [x] = k<x>
    2) [\x.M] = k<f> { f<x, k> = [M] }
    3) [M N](k) = [M] { k<f> = [N] { k<v> = f<v, k> } }

  Again, we have a term as [(\x.a) b], which will translate into:

    k<f>
    { f<x, k> =
        [a] }
    { k<f> =
        [b]
        { k<v> =
            f<v, k> } }

  We immediately have two linear jump redexes (only the first at head position):

    [b]
    { k<x> =
        [a] }

  This is the opposite of the call-by-name! Of course, I should have expected
  that. If [a] contains a free occurrence of x and is thus equal to C[x], we
  will then have:

    [b]
    { k<x> =
        D[k<x>] }

  This is way more problematic. Does Plotkin prove simulation for the full beta
  reduction in here, or just for the call-by-value beta reduction? AAAAAAAAAAA.

  It seems this simply isn't true for the full beta... could we think of a
  counter example? Anyways, let's consider, thus, that b is a value. We have two
  cases then. The first one, where b is a variable:

    k<y>
    { k<x> =
      D[k<x>] }

  This will simplify in one linear head reduction to:

    D[k<y>]

  Ok, this seems fine. I've replaced one variable by the other. Now, the other
  case is when b is an abstraction. We should then have:

    k<f>
    { f<y, k> =
      [c] }
    { k<x> =
      D[k<x>] }

  This will simply reduce to:

    D[k<f>]
    { f<y, k> =
      [c] }

  As we'd have the reduction be from [(\x.a) (\y.c)] to [a[\y.c/x]], if for
  simplicity we assume there's a single x in there, we'd want to have:

    D[k<f> { f<y, k> = [c] }]

  This is just floating! However, the problem is that f can appear free multiple
  times, so we can't just float this in there. We can duplicate it, of course,
  if we are not trying to reduce but rather show that the terms are equal. This
  is enough to show adequacy, but we don't have one-step simulation anymore. We
  would still have it if we allowed for specialization, just like it's done in
  linear logic! But we'd like to have contraction instead for the CPS-calculus.

  Other notions of reduction: though the call-by-name translation can't validate
  eta (we don't want it to!), the call-by-value translation should validate some
  extra notions of reduction. The call-by-value eta reduction can be simulated,
  but it does need the (ETA) rule. It seems that the id-reduction from Moggi's
  calculus, (\x.x) e, can also be simulated, but it requires floating.

*)

Axiom R: relation pseudoterm.

Conjecture R_bind_left:
  LEFT R.

Conjecture R_bind_right:
  RIGHT R.

Conjecture R_lift:
  forall b c,
  R b c ->
  forall i k,
  R (lift i k b) (lift i k c).

Lemma rt_R_bind_left:
  LEFT rt(R).
Proof.
  induction 1.
  - apply rt_step.
    now apply R_bind_left.
  - apply rt_refl.
  - now apply rt_trans with (bind y ts c).
Qed.

Lemma rt_R_bind_right:
  RIGHT rt(R).
Proof.
  induction 1.
  - apply rt_step.
    now apply R_bind_right.
  - apply rt_refl.
  - now apply rt_trans with (bind b ts y).
Qed.

Lemma rt_R_lift:
  forall b c,
  rt(R) b c ->
  forall i k,
  rt(R) (lift i k b) (lift i k c).
Proof.
  induction 1; intros.
  - apply rt_step.
    now apply R_lift.
  - apply rt_refl.
  - now apply rt_trans with (lift i k y).
Qed.

Lemma cbv_simulates_betav:
  forall t e x b c,
  value x ->
  cbv_cps (application (abstraction t e) x) b ->
  cbv_cps (subst x 0 e) c ->
  rt(R) b c.
Proof.
  (* This should follow the description above. *)
  admit.
Admitted.

Lemma cbv_simulates_cbv:
  forall e f,
  cbv e f ->
  forall b c,
  cbv_cps e b ->
  cbv_cps f c ->
  rt(R) b c.
Proof.
  induction 1; intros.
  - rename b into e, b0 into b.
    now apply cbv_simulates_betav with t e x.
  - dependent destruction H0.
    dependent destruction H1.
    assert (c0 = c) by eauto with cps.
    clear H1_0; subst.
    apply cbv_cps_lift_inversion in H0_ as (b1, ?, ?).
    apply cbv_cps_lift_inversion in H1_ as (b2, ?, ?).
    specialize (IHcbv b1 b2); subst.
    apply rt_R_bind_left.
    apply rt_R_lift.
    now apply IHcbv.
  - dependent destruction H1.
    dependent destruction H2.
    assert (b0 = b) by eauto with cps.
    clear H1_; subst.
    apply cbv_cps_lift_inversion in H1_0 as (c1, ?, ?).
    apply cbv_cps_lift_inversion in H2_0 as (c2, ?, ?).
    specialize (IHcbv c1 c2); subst.
    apply rt_R_bind_right.
    apply rt_R_bind_left.
    apply rt_R_lift.
    now apply IHcbv.
Qed.

Lemma cbv_simulation:
  forall e f,
  compatible cbv e f ->
  forall b c,
  cbv_cps e b ->
  cbv_cps f c ->
  rt(R) b c.
Proof.
  induction 1; intros.
  - now apply cbv_simulates_cbv with e f.
  - dependent destruction H0.
    dependent destruction H1.
    apply cbv_cps_lift_inversion in H0 as (c1, ?, ?).
    apply cbv_cps_lift_inversion in H1 as (c2, ?, ?).
    specialize (IHcompatible c1 c2); subst.
    apply rt_R_bind_right.
    apply rt_R_lift.
    now apply IHcompatible.
  - dependent destruction H0.
    dependent destruction H1.
    assert (c0 = c) by eauto with cps.
    clear H1_0; subst.
    apply cbv_cps_lift_inversion in H0_ as (b1, ?, ?).
    apply cbv_cps_lift_inversion in H1_ as (b2, ?, ?).
    specialize (IHcompatible b1 b2); subst.
    apply rt_R_bind_left.
    apply rt_R_lift.
    now apply IHcompatible.
  - dependent destruction H0.
    dependent destruction H1.
    assert (b0 = b) by eauto with cps.
    clear H0_; subst.
    apply cbv_cps_lift_inversion in H0_0 as (c1, ?, ?).
    apply cbv_cps_lift_inversion in H1_0 as (c2, ?, ?).
    specialize (IHcompatible c1 c2); subst.
    apply rt_R_bind_right.
    apply rt_R_bind_left.
    apply rt_R_lift.
    now apply IHcompatible.
Qed.

Local Lemma technical1:
  forall n m,
  weakly_converges
    (bind (jump 0 [CPS.bound (2 + n)]) [void]
       (bind (jump 0 [CPS.bound (3 + m)]) [void]
          (jump 1 [CPS.bound 2; CPS.bound 0])))
    (1 + n).
Proof.
  intros.
  (* Here our term is of the form:

       k<x> { k<f> = k<y> { k<v> = f<v, k> } }

     This will reduce to:

       k<y> { k<v> = x<v, k> } { k<f> = k<y> { k<v> = f<v, k> } }

     Then to:

      x<y, k> { k<v> = x<v, k> } { k<f> = k<y> { k<v> = f<v, k> } }

     Which will then halt at x.
  *)
  eexists; [ eapply star_trans |].
  - (* TODO: we need to automate this... *)
    set (c := jump 1 [CPS.bound 2; CPS.bound 0]).
    set (b := bind (jump 0 [CPS.bound (3 + m)]) [void] c).
    replace (bind (jump 0 [CPS.bound (2 + n)]) [void] b) with
      (context_left Context.context_hole [void] b (jump 0 [CPS.bound (2 + n)]))
      by auto.
    apply star_ctxjmp.
    reflexivity.
  - simpl.
    (* TODO: I think there's an issue with sigma; change this once I fix it! *)
    rewrite lift_distributes_over_bind.
    rewrite lift_distributes_over_jump.
    rewrite apply_parameters_distributes_over_bind.
    rewrite apply_parameters_distributes_over_jump.
    unfold apply_parameters.
    simpl; sigma.
    (* Back to the proof... *)
    apply star_bind_left.
    replace (jump (var 0) [var (S (S (S m)))]) with
      (Context.context_hole (jump 0 [CPS.bound (S (S (S m)))])) by auto.
    apply star_ctxjmp.
    reflexivity.
  - simpl.
    unfold apply_parameters.
    sigma.
    repeat constructor.
Qed.

Local Lemma technical2:
  forall n b,
  weakly_converges
    (bind (jump 0 [CPS.bound (S (S n))]) [void]
      (bind
        (lift 2 1 (bind (jump 1 [CPS.bound 0])
          [void; void] (lift 1 2 b)))
        [void] (jump 1 [CPS.bound 2; CPS.bound 0]))) (1 + n).
Proof.
  intros.
  (* Here our term is of the form:

       k<x> { k<f> = k<f> { f<x, k> = [e] } { k<v> = f<v, k> } }

     This will reduce to:

       k<f> { f<x, k> = [e] } { k<v> = x<v, k> } { ... }

     Then to:

       x<f, k> { f<x, k> = [e] } { k<v> = x<v, k> } { ... }

     Which will then halt at x.
  *)
  eexists; [ eapply star_trans |].
  - replace (jump 0 [CPS.bound (S (S n))]) with
      (Context.context_hole (jump 0 [CPS.bound (S (S n))])) by auto.
    apply star_ctxjmp.
    reflexivity.
  - simpl.
    rewrite apply_parameters_cons.
    rewrite apply_parameters_nil.
    apply star_bind_left.
    rewrite lift_distributes_over_bind; simpl.
    rewrite Metatheory.lift_lift_simplification by lia; simpl.
    rewrite subst_distributes_over_bind; simpl.
    rewrite Metatheory.subst_lift_simplification by lia.
    rewrite lift_distributes_over_bind; simpl.
    rewrite lift_distributes_over_jump; simpl.
    rewrite lift_bound_lt by lia.
    rewrite lift_bound_lt by lia.
    replace (subst (CPS.bound (S (S n))) 0 (lift 1 1 void))
      with void by auto.
    replace (lift 2 2 void) with void by auto.
    replace (lift 2 1 void) with void by auto.
    rewrite Metatheory.lift_lift_simplification by lia; simpl.
    rewrite lift_distributes_over_jump; simpl.
    rewrite lift_bound_lt by lia.
    rewrite lift_bound_ge by lia; simpl.
    rewrite lift_bound_lt by lia; simpl.
    rewrite subst_distributes_over_jump; simpl.
    rewrite subst_bound_eq by lia.
    rewrite lift_bound_ge by lia; simpl.
    rewrite subst_bound_gt by lia; simpl.
    rewrite subst_bound_lt by lia; simpl.
    set (c := (jump (S (S (S n))) [CPS.bound 2; CPS.bound 0])).
    replace (bind (jump 1 [CPS.bound 0]) [void; void] (lift 3 2 b)) with
      (context_left Context.context_hole [void; void] (lift 3 2 b)
      (jump 1 [CPS.bound 0])) by auto.
    apply star_ctxjmp.
    reflexivity.
  - simpl.
    rewrite apply_parameters_cons.
    rewrite apply_parameters_nil.
    sigma.
    do 4 constructor.
Qed.

Local Lemma technical3:
  forall b k n,
  weakly_converges b (1 + k) ->
  weakly_converges
    (bind (jump 0 [CPS.bound (S (S n))]) [void]
       (bind (lift 2 1 b) [void]
          (jump 1 [CPS.bound 2; CPS.bound 0])))
    (1 + k).
Proof.
  intros.
  (* Here our term is of the form:

      k<x> { k<f> = [e] { k<v> = f<v, k> } }

     Where we know that [e] halts at some variable free y. This reduces to:

       [e] { k<v> = x<v, k> } { ... }

     Which we know, by the renaming conventions, will still jump to y.
   *)
  destruct H as (c, ?, ?).
  eexists; [ eapply star_trans |].
  - apply star_bind_right.
    apply star_bind_left.
    apply star_lift.
    eassumption.
  - replace (jump 0 [CPS.bound (S (S n))]) with
      (Context.context_hole (jump 0 [CPS.bound (S (S n))])) by auto.
    apply star_ctxjmp.
    reflexivity.
  - constructor; simpl.
    rewrite apply_parameters_cons.
    rewrite apply_parameters_nil.
    rewrite lift_distributes_over_bind.
    rewrite subst_distributes_over_bind.
    constructor.
    rewrite Metatheory.lift_lift_simplification by lia; simpl.
    eapply converges_subst.
    + eapply converges_lift.
      * eassumption.
      * rewrite lift_bound_ge by lia; simpl.
        reflexivity.
    + now rewrite subst_bound_gt by lia.
Qed.

Local Lemma technical4:
  forall b c k,
  weakly_converges c (1 + k) ->
  weakly_converges
    (bind (bind (jump 1 [CPS.bound 0]) [void; void] b)
       [void]
       (bind (lift 2 1 c) [void]
          (jump 1 [CPS.bound 2; CPS.bound 0])))
    (1 + k).
Proof.
  intros.
  (* Here our term is of the form:

       k<f> { f<x, k> = [e] } { k<f> = [f] { k<v> = f<v, k> } }

     And we know that [f] halts to a free variable y. This will reduce to:

       [f] { k<v> = f<v, k> } { f<x, k> = [e] } { ... }

     Immediately we know that this halts to y due to the renaming conventions.
   *)
   destruct H as (d, ?, ?).
   eexists; [ eapply star_trans |].
   - apply star_bind_right.
     apply star_bind_left.
     apply star_lift.
     eassumption.
   - replace (bind (jump 1 [CPS.bound 0]) [void; void] b) with
       (context_left Context.context_hole [void; void] b (jump 1 [CPS.bound 0]))
       by auto.
     apply star_ctxjmp.
     reflexivity.
   - simpl.
     rewrite apply_parameters_cons.
     rewrite apply_parameters_nil.
     do 2 constructor.
     rewrite lift_distributes_over_bind.
     rewrite Metatheory.lift_lift_simplification by lia; simpl.
     rewrite subst_distributes_over_bind; simpl.
     rewrite Metatheory.subst_lift_simplification by lia.
     constructor.
     eapply converges_lift.
     + eassumption.
     + now rewrite lift_bound_ge by lia.
Qed.

Local Lemma technical5:
  forall b c k,
  weakly_converges b (1 + k) ->
  weakly_converges
    (bind (lift 1 1 b) [void]
       (bind c [void]
          (jump 1 [CPS.bound 2; CPS.bound 0])))
    (1 + k).
Proof.
  intros.
  (* Here our term is simply of the form:

       [e f](k) = [e] { k<f> = [f] { k<v> = f<v, k> } }

     And we know that [e] halts to a free variable y. Thus we know that by the
     renaming conventions we will reduce to y after applying just the steps that
     [e] requires to get there.
   *)
  destruct H as (d, ?, ?).
  eexists.
  - apply star_bind_left.
    apply star_lift.
    eassumption.
  - constructor.
    eapply converges_lift.
    + eassumption.
    + now rewrite lift_bound_ge by lia.
Qed.

Lemma termination_nonvalue:
  forall e,
  ~value e ->
  normal cbv e ->
  forall c,
  cbv_cps e c ->
  exists2 k,
  weakly_converges c (1 + k) & free k e.
Proof.
  (* This one is way more annoying than the CBN one... however, we still follow
     by case analysis. *)
  induction e; intros.
  - exfalso.
    apply H.
    constructor.
  - exfalso.
    apply H.
    constructor.
  - clear H.
    destruct e1.
    + clear IHe1.
      dependent destruction H1.
      dependent destruction H1_.
      apply cbv_cps_lift_inversion in H1_0 as (b, ?, ?); subst.
      destruct e2.
      * (* In here, the expression is like x y. *)
        dependent destruction H.
        rewrite lift_distributes_over_jump; simpl.
        rewrite lift_bound_lt by lia.
        rewrite lift_bound_ge by lia; simpl.
        exists n.
        (* TODO: refactor, please? *)
        apply technical1.
        inversion_clear 1.
        inversion_clear H1.
        contradiction.
      * (* In here, the expression is like x (\y.e). *)
        dependent destruction H.
        apply cbv_cps_lift_inversion in H as (c, ?, ?); subst.
        exists n.
        (* TODO: refactor...? *)
        apply technical2.
        inversion_clear 1.
        inversion_clear H2.
        contradiction.
      * (* In here, the expression is like x (e f). This thus follows by the
           inductive hypothesis. TODO: refactor... *)
        destruct IHe2 with b as (k, ?, ?).
        inversion 1.
        intros e3 ?H.
        apply H0 with (application n e3).
        constructor 3.
        constructor.
        assumption.
        assumption.
        exists k.
        now apply technical3.
        inversion_clear 1.
        contradiction.
    + (* In here, the expression is like (\x.e) f. So, the only way this is not
         a redex is if f is not a value (and can't become one). So this will
         follow directly by the inductive hypothesis. *)
      clear IHe1.
      dependent destruction H1.
      apply cbv_cps_lift_inversion in H1_0 as (d, ?, ?); subst.
      destruct IHe2 with d as (k, ?, ?).
      * intros ?.
        apply H0 with (subst e2 0 e1).
        now constructor.
      * intros e3 ?.
        apply H0 with (application (abstraction t e1) e3).
        constructor 3; auto with cps.
      * assumption.
      * exists k.
        (* TODO: refactor... *)
        dependent destruction H1_.
        now apply technical4.
        inversion_clear 1.
        contradiction.
    + (* In here, the expression is like (e f) g. So this clearly follows by
         the inductive hypothesis on the left. *)
      clear IHe2.
      dependent destruction H1.
      apply cbv_cps_lift_inversion in H1_ as (d, ?, ?); subst.
      destruct IHe1 with d as (k, ?, ?).
      * inversion 1.
      * intros e3 ?.
        apply H0 with (application e3 e2).
        now constructor 2.
      * assumption.
      * exists k.
        (* TODO: refactor... *)
        now apply technical5.
        inversion_clear 1.
        contradiction.
Qed.

Lemma termination:
  forall e,
  normal cbv e ->
  forall c,
  cbv_cps e c ->
  exists k,
  weakly_converges c k.
Proof.
  intros.
  destruct value_dec with e as [ ?H | ?H ].
  - exists 0, c.
    + apply star_refl.
    + destruct H1.
      * dependent destruction H0.
        constructor.
      * dependent destruction H0.
        do 2 constructor.
  - destruct termination_nonvalue with e c as (k, ?, ?).
    + assumption.
    + assumption.
    + assumption.
    + now exists (1 + k).
Qed.

Lemma normal_form_preservation:
  forall e,
  normal (compatible cbv) e ->
  forall c,
  cbv_cps e c ->
  SN step c.
Proof.
  intros.
  apply SN_subset with (union beta smol).
  - apply step_characterization.
  - apply shrinking_preserves_strong_normalization.
    + exact smol_is_shrinking.
    + apply uniform_normalization.
      admit.
Admitted.

(* -------------------------------------------------------------------------- *)

Definition cbv_terminates (e: term): Prop :=
  exists2 v,
  value v & rt(cbv) e v.

Lemma sn_cbv_terminates:
  forall e,
  cbv_terminates e -> SN cbv e.
Proof.
  intros.
  destruct H as (v, ?, ?).
  apply clos_rt_rt1n in H0.
  induction H0.
  - rename x into e.
    constructor; intros f ?.
    exfalso.
    eapply cbv_implies_nonvalue with e f; auto.
  - clear H1.
    constructor; intros w ?.
    assert (y = w).
    + apply cbv_is_a_function with x; auto.
    + subst; firstorder.
Qed.

Lemma adequacy_only_if:
  forall e,
  closed e ->
  forall c,
  cbv_cps e c ->
  cbv_terminates e ->
  cps_terminates c.
Proof.
  intros.
  generalize dependent c.
  apply sn_cbv_terminates in H1.
  induction H1 using SN_ind.
  destruct cbv_is_decidable with x; intros.
  - rename x into e; clear H1 H2.
    destruct termination with e c as (k, ?).
    + assumption.
    + assumption.
    + now exists k.
  - rename c into b.
    destruct e as (y, ?).
    assert (exists c, cbv_cps y c) as (c, ?); eauto with cps.
    assert (rt(R) b c).
    + apply cbv_simulation with x y; auto.
      now constructor.
    + destruct H2 with y c as (k, ?).
      * apply t_step.
        assumption.
      * (* Reduction can't introduce free variables! *)
        admit.
      * assumption.
      * (* Of course, as R is contained in the equational theory... then this
           will follow by bisimulation. *)
        admit.
Admitted.

Lemma adequacy_if:
  forall e,
  closed e ->
  forall b,
  cbv_cps e b ->
  cps_terminates b ->
  cbv_terminates e.
Proof.
  admit.
Admitted.

Theorem adequacy:
  forall e,
  closed e ->
  forall c,
  cbv_cps e c ->
  cbv_terminates e <-> cps_terminates c.
Proof.
  split; intros.
  - apply adequacy_only_if with e; auto.
  - apply adequacy_if with c; auto.
Qed.

(* -------------------------------------------------------------------------- *)

Lemma cbv_cps_is_compositional:
  forall b1 b2 e1 e2,
  cbv_cps e1 b1 ->
  cbv_cps e2 b2 ->
  [b1 ~~ b2] ->
  forall (h: context) c1 c2,
  cbv_cps (h e1) c1 ->
  cbv_cps (h e2) c2 ->
  [c1 ~~ c2].
Proof.
  induction h; simpl; intros.
  - assert (b1 = c1); eauto 2 with cps.
    assert (b2 = c2); eauto 2 with cps.
    subst; assumption.
  - dependent destruction H2.
    dependent destruction H3.
    apply cbv_cps_lift_inversion in H2 as (d1, ?, ?).
    apply cbv_cps_lift_inversion in H3 as (d2, ?, ?).
    subst.
    apply barb_bind_right.
    apply barb_lift.
    apply IHh; auto.
  - dependent destruction H2.
    dependent destruction H3.
    assert (c0 = c); eauto 2 with cps.
    subst; clear H2_0 H3_0.
    apply cbv_cps_lift_inversion in H2_ as (d1, ?, ?).
    apply cbv_cps_lift_inversion in H3_ as (d2, ?, ?).
    subst.
    apply barb_bind_left.
    apply barb_lift.
    apply IHh; auto.
  - dependent destruction H2.
    dependent destruction H3.
    assert (b0 = b); eauto 2 with cps.
    subst; clear H2_ H3_.
    apply cbv_cps_lift_inversion in H2_0 as (d1, ?, ?).
    apply cbv_cps_lift_inversion in H3_0 as (d2, ?, ?).
    subst.
    apply barb_bind_right.
    apply barb_bind_left.
    apply barb_lift.
    apply IHh; auto.
Qed.

Local Hint Resolve cbv_cps_is_compositional: cps.

Definition cbv_equivalent e f: Prop :=
  forall h: context,
  closed (h e) ->
  closed (h f) ->
  cbv_terminates (h e) <-> cbv_terminates (h f).

Corollary denotational_soundness:
  forall e b,
  cbv_cps e b ->
  forall f c,
  cbv_cps f c ->
  [b ~~ c] -> cbv_equivalent e f.
Proof.
  split; intros.
  - assert (exists b', cbv_cps (h e) b') as (b', ?); auto with cps.
    assert (exists c', cbv_cps (h f) c') as (c', ?); auto with cps.
    apply adequacy with c'.
    + assumption.
    + assumption.
    + apply adequacy with (h e) b' in H4.
      * assert [b' ~~ c']; eauto 2 with cps.
        apply cps_terminates_barb with b'; auto.
      * assumption.
      * assumption.
  - assert (exists b', cbv_cps (h e) b') as (b', ?); auto with cps.
    assert (exists c', cbv_cps (h f) c') as (c', ?); auto with cps.
    apply adequacy with b'.
    + assumption.
    + assumption.
    + apply adequacy with (h f) c' in H4.
      * assert [b' ~~ c']; eauto 2 with cps.
        apply cps_terminates_barb with c'; auto with cps.
      * assumption.
      * assumption.
Qed.

(* -------------------------------------------------------------------------- *)

(* Reduction may be reordered w.r.t. taking subterms: if we take a subterm and
   then reduce it, we may instead reduce inside of the term and only then take
   the (reduced) subterm. This lemma is a local copy of the one proved in the
   call-by-name file. *)

Lemma bar:
  forall e,
  SN full e ->
  SN (union full (transp subterm)) e.
Proof.
  intros.
  apply reordering_preserves_sn.
  - apply local_reordering.
    intros a c (b, ?, ?).
    unfold transp in H0.
    destruct H0.
    + exists (abstraction t c); eauto with cps.
    + exists (application c x); eauto with cps.
    + exists (application f c); eauto with cps.
  - intros a.
    apply subterm_is_well_founded.
  - assumption.
Qed.

Lemma sn_beta_lift:
  forall c,
  SN beta c ->
  forall i k,
  SN beta (lift i k c).
Proof.
  induction 1; intros.
  constructor; intros y ?.
  destruct beta_lift_inversion with i k x y as (z, ?); auto.
  subst.
  apply H0.
  now apply beta_unlift with i k.
Qed.

Lemma sn_beta_bind_jump:
  forall ts c,
  SN beta c ->
  SN beta (bind (jump 1 [CPS.bound 0]) ts c).
Proof.
  induction 1; intros.
  constructor; intros y ?.
  unfold transp in H1.
  dependent destruction H1.
  - destruct h; simpl in x; discriminate.
  - dependent destruction H1.
  - apply H0.
    assumption.
Qed.

Lemma lambda_sn_implies_beta_normal_form:
  forall e,
  SN full e ->
  forall b,
  cbv_cps e b -> WN beta b.
Proof.
  intros e ?.
  apply bar in H.
  induction H using SN_ind; intros.
  destruct x.
  - clear H2.
    dependent destruction H0.
    eexists.
    + eauto with cps.
    + inversion 1.
  - dependent destruction H0.
    apply cbv_cps_lift_inversion in H0 as (c, ?, ?); subst.
    apply uniform_normalization.
    apply sn_beta_bind_jump.
    apply sn_beta_lift.
    apply uniform_normalization.
    apply H2 with x; auto.
    apply t_step; right; constructor.
  - admit.
Admitted.

Theorem preservation_of_strong_normalization:
  forall e,
  SN full e ->
  forall b,
  cbv_cps e b -> SN step b.
Proof.
  intros.
  apply SN_subset with (union beta smol).
  - apply step_characterization.
  - apply shrinking_preserves_strong_normalization.
    + apply smol_is_shrinking.
    + apply uniform_normalization.
      apply lambda_sn_implies_beta_normal_form with e; auto.
Qed.

(* -------------------------------------------------------------------------- *)

Fixpoint cbv_type (t: type): pseudoterm :=
  match t with
  | base =>
    CPS.base
  | arrow t s =>
    negation [negation [cbv_type s]; cbv_type t]
  end.

Definition cbv_env (g: env): list pseudoterm :=
  map (fun t => cbv_type t) g.

Lemma cbv_type_association:
  forall t g n,
  item t g n ->
  item (cbv_type t) (cbv_env g) n.
Proof.
  induction 1; simpl; intros.
  - constructor.
  - now constructor.
Qed.

Lemma simple_cbv_type:
  forall t,
  simple (cbv_type t).
Proof.
  induction t; simpl.
  - repeat constructor.
  - now repeat constructor.
Qed.

Global Hint Resolve simple_cbv_type: cps.

Lemma valid_env_cbv_env:
  forall g,
  valid_env (cbv_env g).
Proof.
  induction g; simpl.
  - constructor.
  - repeat constructor; auto with cps.
Qed.

Global Hint Resolve valid_env_cbv_env: cps.

Section TypePreservation.

  Local Notation N ts :=
    (negation ts).

  Local Notation DN ts :=
    (N [N ts]).

  (* This has the same problem as CBN. In the CPS translation defined above, we
     simply ignore types as to avoid carrying a context around and to keep it a
     function, so in here we simply assume that if we don't have the correct
     types at binders we can still type it anyways. To be fair, this is closer
     to the Curry-style definition that Thielecke gave in his PhD thesis. TODO:
     can we find an elegant solution to this? *)

  Hypothesis ignore_void_typing:
    forall g b ts c,
    TypeSystem.typing g (bind b ts c) void ->
    TypeSystem.typing g (bind b (repeat void (length ts)) c) void.

  Theorem cbv_type_preservation:
    forall g e t,
    typing g e t ->
    forall c,
    cbv_cps e c ->
    TypeSystem.typing (N [cbv_type t] :: cbv_env g) c void.
  Proof.
    induction 1; simpl; intros.
    (* Case: bound var. *)
    - dependent destruction H0.
      apply cbv_type_association in H.
      constructor 2 with [cbv_type t].
      + constructor.
        * repeat constructor; auto with cps.
        * now constructor.
      + repeat constructor; auto with cps.
    (* Case: abstraction. *)
    - dependent destruction H0.
      apply cbv_cps_lift_inversion in H0 as (c, ?, ?); subst.
      apply ignore_void_typing with (ts := [N [cbv_type s]; cbv_type t]).
      constructor; simpl.
      + constructor 2 with [N [N [cbv_type s]; cbv_type t]].
        * repeat constructor; auto with cps.
        * repeat constructor; auto with cps.
      + eapply typing_lift with (us := [DN [N [cbv_type s]; cbv_type t]]).
        * now apply IHtyping.
        * repeat constructor; auto with cps.
        * repeat constructor.
    (* Case: application. *)
    - dependent destruction H1.
      apply cbv_cps_lift_inversion in H1_ as (b', ?, ?); subst.
      apply cbv_cps_lift_inversion in H1_0 as (c', ?, ?); subst.
      rename b' into b, c' into c.
      apply ignore_void_typing with (ts := [N [N [cbv_type s]; cbv_type t]]).
      constructor; simpl.
      + eapply typing_lift with (us := [N [cbv_type s]]).
        * now apply IHtyping1.
        * repeat constructor; auto with cps.
        * repeat constructor.
      + eapply ignore_void_typing with (ts := [cbv_type t]).
        constructor; simpl.
        * eapply typing_lift with
            (us := [N [N [cbv_type s]; cbv_type t]; N [cbv_type s]]).
          (* TODO: refactor me, will you? *)
          now apply IHtyping2.
          repeat constructor; auto with cps.
          repeat constructor.
        * repeat econstructor; eauto with cps.
  Qed.

  Corollary cbv_strong_normalization:
    forall g e t,
    typing g e t ->
    SN (compatible cbv) e.
  Proof.
    intros.
    (* We could use the strong normalization for CBN to prove this, of course,
       since the compatible closure of CBV reduction is contained within the
       full beta reduction. However, we can still do this by using our own type
       preservation and simulation results. So let's do that. *)
    assert (exists b, cbv_cps e b) as (b, ?) by eauto with cps.
    apply cbv_type_preservation with (c := b) in H; auto.
    (* TODO: fix me! We need to use strong normalization for full reduction
       modulo the structural equivalence in order to make this go through. *)
    apply strong_normalization in H.
    generalize dependent e.
    induction H using SN_ind; intros.
    constructor; intros f ?.
    assert (exists c, cbv_cps f c) as (c, ?) by eauto with cps.
    apply H2 with c.
    - (* TODO: fix this once we set the proper relations in the simulation. *)
      apply cbv_simulation with e f x c in H1; auto.
      admit.
    - assumption.
  Admitted.

End TypePreservation.
