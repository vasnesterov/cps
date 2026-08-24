(******************************************************************************)
(*   Copyright (c) 2019--2025 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import Arith.
Require Import Relations.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.Syntax.
Require Import Local.Context.
Require Import Local.AbstractRewriting.
Require Import Local.Equational.
Require Import Local.Reduction.
Require Import Local.Residuals.
Require Import Local.Confluence.

Import ListNotations.

(* The following method is present on the "Factorization and Normalization,
   Essentially" paper, and was hinted to me by dr. Accattoli through private
   communication. This seems way simpler than what I was trying to do. *)

(* TODO: we have some unusual rules here... perhaps we should name them. *)

Inductive inner: relation pseudoterm :=
  | inner_nonstatic_ctxjmp:
    forall h xs ts c,
    nonstatic h ->
    length xs = length ts ->
    inner (bind (h (jump #h xs)) ts c)
      (bind
         (h (apply_parameters xs 0 (lift (S #h) (length ts) c)))
         ts c)
  | inner_bind_left:
    LEFT inner
  | inner_bind_right:
    forall b ts c1 c2,
    beta c1 c2 ->
    inner (bind b ts c1) (bind b ts c2).

Lemma beta_inner:
  inclusion inner beta.
Proof.
  induction 1; auto with cps.
Qed.

Global Hint Resolve beta_inner: cps.

Lemma step_inner:
  inclusion inner step.
Proof.
  auto with cps.
Qed.

Global Hint Resolve step_inner: cps.

Inductive leftmost_marked: bool -> redexes -> Prop :=
  | leftmost_marked_bound:
    forall n,
    leftmost_marked false (redexes_bound n)
  | leftmost_marked_type:
    forall x ts,
    leftmost_marked false (redexes_type x ts)
  | leftmost_marked_jump:
    forall r k xs,
    leftmost_marked r (redexes_jump r k xs)
  | leftmost_marked_bind:
    forall r b ts c,
    leftmost_marked r b ->
    leftmost_marked r (redexes_bind b ts c).

Lemma leftmost_marked_mark:
  forall b,
  leftmost_marked false (mark b).
Proof.
  induction b; simpl.
  - constructor.
  - constructor.
  - constructor.
  - now constructor.
Qed.

(* Notice that we are not assuming that parallel inner reduction has at least
   one mark as we do in the standard parallel reduction, mostly because there's
   no need to. We could, of course, do it anyways. *)

Definition parallel_inner: relation pseudoterm :=
  fun b c =>
    exists2 r,
    residuals [] (mark b) r (mark c) & leftmost_marked false r.

Lemma inner_parallel_inner:
  inclusion inner parallel_inner.
Proof.
  induction 1.
  - (* Very similar to the [parallel_beta] lemma! *)
    exists (redexes_bind (mark_context h (redexes_jump true #h xs)) ts
      (mark c)); simpl.
    + constructor.
      * do 2 rewrite <- mark_context_is_sound; simpl.
        apply residuals_mark_context.
        rewrite mark_apply_parameters_is_sound.
        rewrite mark_lift_is_sound.
        rewrite <- H0.
        constructor.
        rewrite <- residuals_context_to_env_length.
        apply item_insert_head with (k := 0).
        constructor.
      * apply residuals_term.
    + (* Clearly true, as h is nonstatic! *)
      constructor; clear c.
      generalize (redexes_jump true #h xs) as c; intros.
      clear H0 xs ts.
      induction H using nonstatic_ind; simpl; intros.
      * constructor.
        apply leftmost_marked_mark.
      * now constructor.
  - destruct IHinner as (r, ?, ?).
    exists (redexes_bind r ts (mark c)); simpl.
    + constructor.
      * now apply residuals_tail with (g := []).
      * rewrite app_nil_r.
        apply residuals_term.
    + now constructor.
  - apply parallel_beta in H as (r, ?, ?).
    exists (redexes_bind (mark b) ts r); simpl.
    + constructor.
      * apply residuals_term.
      * now apply residuals_tail with (g := []).
    + constructor.
      apply leftmost_marked_mark.
Qed.

Local Hint Resolve inner_parallel_inner: cps.

(* -------------------------------------------------------------------------- *)
(* Some auxiliary results about static contexts. *)

Lemma static_compose_context_inversion:
  forall h r,
  static (compose_context h r) -> static h /\ static r.
Proof.
  induction h; simpl; intros.
  - split; auto with cps.
  - dependent destruction H.
    destruct IHh with r; auto.
    split; auto with cps.
  - exfalso.
    inversion H.
Qed.

Lemma nonstatic_compose_context:
  forall h r,
  nonstatic h ->
  nonstatic (compose_context h r).
Proof.
  intros h r ? ?.
  apply H.
  now apply static_compose_context_inversion in H0 as (?, ?).
Qed.

Lemma nonstatic_compose_context_right:
  forall h b ts,
  nonstatic (compose_context h (context_right b ts context_hole)).
Proof.
  intros h b ts ?.
  apply static_compose_context_inversion in H as (?, ?).
  inversion H0.
Qed.

(* -------------------------------------------------------------------------- *)
(* Some auxiliary results about the leftmost mark. *)

Lemma leftmost_marked_jump_inversion:
  forall x r k xs,
  leftmost_marked x (redexes_jump r k xs) ->
  r = x.
Proof.
  intros.
  now inversion H.
Qed.

Lemma leftmost_marked_bind_inversion:
  forall x b ts c,
  leftmost_marked x (redexes_bind b ts c) ->
  leftmost_marked x b.
Proof.
  intros.
  now inversion H.
Qed.

Lemma leftmost_marked_dec:
  forall r,
  leftmost_marked false r \/ leftmost_marked true r.
Proof.
  induction r.
  - left; constructor.
  - left; constructor.
  - destruct r.
    + right; constructor.
    + left; constructor.
  - destruct IHr1.
    + left; now constructor.
    + right; now constructor.
Qed.

Lemma leftmost_marked_count:
  forall r,
  leftmost_marked true r ->
  redexes_count r > 0.
Proof.
  induction r; intros.
  - inversion H.
  - inversion H.
  - apply leftmost_marked_jump_inversion in H; subst.
    simpl; lia.
  - simpl.
    assert (redexes_count r1 > 0).
    + apply IHr1.
      eapply leftmost_marked_bind_inversion; eauto.
    + lia.
Qed.

Lemma leftmost_marked_mark_context:
  forall h,
  static h ->
  forall x r,
  leftmost_marked x r ->
  leftmost_marked x (mark_context h r).
Proof.
  induction 1; simpl; intros.
  - assumption.
  - constructor; auto.
Qed.

Lemma leftmost_marked_residuals:
  forall g a r b,
  residuals g a r b ->
  leftmost_marked false a ->
  leftmost_marked false r ->
  leftmost_marked false b.
Proof.
  induction 1; intros Ha Hr.
  - constructor.
  - constructor.
  - assumption.
  - exfalso.
    apply leftmost_marked_jump_inversion in Hr.
    discriminate.
  - constructor.
    apply IHresiduals1.
    + eapply leftmost_marked_bind_inversion; eauto.
    + eapply leftmost_marked_bind_inversion; eauto.
Qed.

Lemma leftmost_marked_pick_false:
  forall r,
  leftmost_marked false r ->
  redexes_count r > 0 ->
  exists s,
  subset s r /\ redexes_count s = 1 /\ leftmost_marked false s.
Proof.
  induction r; intros.
  - exfalso; inversion H0.
  - exfalso; inversion H0.
  - exfalso.
    apply leftmost_marked_jump_inversion in H; subst.
    inversion H0.
  - assert (leftmost_marked false r1) by
      (eapply leftmost_marked_bind_inversion; eauto).
    simpl in H0.
    destruct (le_gt_dec (redexes_count r2) 0).
    + assert (redexes_count r1 > 0) by lia.
      destruct IHr1 as (s, (?, (?, ?))); auto.
      exists (redexes_bind s ts (mark (unmark r2))); repeat split.
      * constructor; auto.
        apply subset_mark_unmark.
      * simpl.
        rewrite redexes_count_mark.
        lia.
      * now constructor.
    + destruct redexes_pick with r2 as (s, ?, ?); try lia.
      exists (redexes_bind (mark (unmark r1)) ts s); repeat split.
      * constructor; auto.
        apply subset_mark_unmark.
      * simpl.
        rewrite redexes_count_mark.
        lia.
      * constructor.
        apply leftmost_marked_mark.
Qed.

Lemma leftmost_marked_pick_true:
  forall r,
  leftmost_marked true r ->
  exists s,
  subset s r /\ redexes_count s = 1 /\ leftmost_marked true s.
Proof.
  induction r; intros.
  - inversion H.
  - inversion H.
  - apply leftmost_marked_jump_inversion in H; subst.
    exists (redexes_jump true f xs); repeat split.
    + constructor.
    + constructor.
  - assert (leftmost_marked true r1) by
      (eapply leftmost_marked_bind_inversion; eauto).
    destruct IHr1 as (s, (?, (?, ?))); auto.
    exists (redexes_bind s ts (mark (unmark r2))); repeat split.
    + constructor; auto.
      apply subset_mark_unmark.
    + simpl.
      rewrite redexes_count_mark.
      lia.
    + now constructor.
Qed.

(* -------------------------------------------------------------------------- *)
(* Reading an inner step back from a set of residuals. *)

Lemma inner_residuals_ctxjmp:
  forall h,
  nonstatic h ->
  forall k xs c,
  item (Some (length xs, c)) (residuals_context_to_env h) k ->
  inner (h (jump k xs)) (h (apply_parameters xs 0
    (lift (S k) (length xs) (unmark c)))).
Proof.
  induction h; simpl; intros.
  (* Case: hole. *)
  - exfalso.
    apply H.
    constructor.
  (* Case: left. *)
  - assert (nonstatic h).
    + intro; apply H.
      now constructor.
    + destruct (Nat.eq_dec k #h); subst.
      (* The jump happens right now. *)
      * apply item_ignore_head in H0.
        -- rewrite residuals_context_to_env_length in H0.
           replace (#h - #h) with 0 in H0 by lia.
           dependent destruction H0.
           rewrite unmark_mark_is_sound.
           rewrite x.
           apply inner_nonstatic_ctxjmp; auto.
        -- rewrite residuals_context_to_env_length.
           auto.
      (* Not yet; follow by induction. *)
      * apply inner_bind_left.
        apply IHh; auto.
        eapply item_ignore_tail; eauto.
        destruct (le_gt_dec (length (residuals_context_to_env h)) k).
        -- exfalso.
           apply item_valid_index in H0.
           rewrite app_length in H0; simpl in H0.
           rewrite residuals_context_to_env_length in H0, l.
           lia.
        -- assumption.
  (* Case: right. *)
  - apply inner_bind_right.
    apply beta_residuals_ctxjmp.
    eapply item_ignore_tail; eauto.
    destruct (le_gt_dec (length (residuals_context_to_env h)) k).
    + exfalso.
      apply item_ignore_head in H0; auto.
      apply item_repeat in H0.
      discriminate.
    + assumption.
Qed.

Lemma inner_residuals:
  forall r,
  redexes_count r = 1 ->
  forall a b h,
  (nonstatic h \/ leftmost_marked false r) ->
  residuals (residuals_context_to_env h) (mark a) r (mark b) ->
  inner (h a) (h b).
Proof.
  induction r; simpl; intros.
  - inversion H.
  - inversion H.
  (* Case: jump. *)
  - destruct r.
    + assert (nonstatic h).
      * destruct H0; auto.
        exfalso.
        apply leftmost_marked_jump_inversion in H0.
        discriminate.
      * clear H H0.
        dependent destruction H1.
        destruct a; try discriminate.
        dependent destruction x0.
        rewrite <- unmark_mark_is_sound with b.
        rewrite <- x; clear x.
        rewrite unmark_apply_parameters.
        rewrite unmark_lift.
        now apply inner_residuals_ctxjmp.
    + inversion H.
  (* Case: bind. *)
  - dependent destruction H1.
    destruct a; try discriminate.
    dependent destruction x0.
    destruct b; try discriminate.
    dependent destruction x.
    destruct (Nat.eq_dec (redexes_count r2) 0).
    (* The mark is on the left hand side. *)
    + assert (a2 = b2) by eauto with cps; subst.
      rename b1 into a2, b2 into b.
      replace (bind a1 ts b) with (context_left context_hole ts b a1) by auto.
      replace (bind a2 ts b) with (context_left context_hole ts b a2) by auto.
      do 2 rewrite <- compose_context_is_sound.
      apply IHr1.
      * lia.
      * destruct H0.
        -- left.
           now apply nonstatic_compose_context.
        -- right.
           eapply leftmost_marked_bind_inversion; eauto.
      * rewrite residuals_context_to_env_compose.
        assumption.
    (* The mark is on the right hand side. *)
    + assert (redexes_count r1 = 0) by lia.
      assert (a1 = b1) by eauto with cps; subst.
      rename b1 into a, a2 into b1.
      replace (bind a ts b1) with (context_right a ts context_hole b1) by auto.
      replace (bind a ts b2) with (context_right a ts context_hole b2) by auto.
      do 2 rewrite <- compose_context_is_sound.
      apply IHr2.
      * lia.
      * left.
        apply nonstatic_compose_context_right.
      * rewrite residuals_context_to_env_compose.
        assumption.
Qed.

Lemma parallel_inner_rt_inner:
  inclusion parallel_inner rt(inner).
Proof.
  intros b c ?.
  destruct H as (r, ?, ?).
  generalize dependent c.
  generalize dependent b.
  revert H0.
  (* Proceed by induction on the maximum development length, as we do for the
     usual parallel reduction relation. *)
  induction (finite_development r) using SN_ind.
  clear s; rename x into r, H2 into IH.
  intros ? b c ?.
  (* Is there anything left to reduce? *)
  destruct (le_gt_dec (redexes_count r) 0).
  (* There isn't, so we're already done. *)
  - assert (redexes_count r = 0) by lia.
    assert (mark b = mark c) by eauto with cps.
    apply mark_is_injective in H2; subst.
    apply rt_refl.
  (* There is; pick a redex which is not the leftmost one. *)
  - destruct leftmost_marked_pick_false with r as (s, (?, (?, ?))); auto.
    (* Since s is a subset of r, we can reduce it on r. *)
    assert (exists rs, residuals [] r s rs) as (rs, ?) by eauto 7 with cps.
    (* Similarly, it's compatible with b, thus we may reduce it in there. *)
    assert (exists d, residuals [] (mark b) s d) as (d, ?) by eauto 9 with cps.
    (* As b has no marks, d can't possibly have marks as well. *)
    rewrite mark_unmark_is_sound with d in H5 by eauto with cps.
    (* We can reduce the remaining redexes and reach c from there. *)
    assert (residuals [] (mark (unmark d)) rs (mark c)).
    + eapply partial_development; eauto with cps.
    + (* As s has a single mark, which is not the leftmost one, we may perform
         an inner step in here. *)
      assert (inner (context_hole b) (context_hole (unmark d))).
      * apply inner_residuals with (r := s); auto.
      * simpl in H7.
        apply rt_trans with (unmark d).
        -- now apply rt_step.
        -- (* The remaining redexes still avoid the leftmost position. *)
           apply IH with (y := rs); auto.
           ++ apply t_step.
              apply development_mk with s; auto.
              lia.
           ++ eapply leftmost_marked_residuals; eauto.
Qed.

Local Hint Resolve parallel_inner_rt_inner: cps.

Lemma rt_inner_and_rt_parallel_inner_are_equivalent:
  same_relation rt(inner) rt(parallel_inner).
Proof.
  split; induction 1; eauto with cps.
Qed.

(* -------------------------------------------------------------------------- *)
(* Reading a head step back from a set of residuals, and vice-versa. *)

Lemma head_residuals_ctxjmp:
  forall h,
  static h ->
  forall k xs c,
  item (Some (length xs, c)) (residuals_context_to_env h) k ->
  head (h (jump k xs)) (h (apply_parameters xs 0
    (lift (S k) (length xs) (unmark c)))).
Proof.
  induction 1; simpl; intros.
  (* Case: hole. *)
  - exfalso.
    inversion H.
  (* Case: left. *)
  - destruct (Nat.eq_dec k #h); subst.
    (* The jump happens right now. *)
    + apply item_ignore_head in H0.
      * rewrite residuals_context_to_env_length in H0.
        replace (#h - #h) with 0 in H0 by lia.
        dependent destruction H0.
        rewrite unmark_mark_is_sound.
        rewrite x.
        apply (head_longjmp h context_hole); auto with cps.
      * rewrite residuals_context_to_env_length.
        auto.
    (* Not yet; follow by induction. *)
    + apply head_bind_left.
      apply IHstatic.
      eapply item_ignore_tail; eauto.
      destruct (le_gt_dec (length (residuals_context_to_env h)) k).
      * exfalso.
        apply item_valid_index in H0.
        rewrite app_length in H0; simpl in H0.
        rewrite residuals_context_to_env_length in H0, l.
        lia.
      * assumption.
Qed.

Lemma head_residuals:
  forall r,
  redexes_count r = 1 ->
  leftmost_marked true r ->
  forall a b h,
  static h ->
  residuals (residuals_context_to_env h) (mark a) r (mark b) ->
  head (h a) (h b).
Proof.
  induction r; simpl; intros.
  - inversion H.
  - inversion H.
  (* Case: jump. *)
  - destruct r.
    + clear H.
      dependent destruction H2.
      destruct a; try discriminate.
      dependent destruction x0.
      rewrite <- unmark_mark_is_sound with b.
      rewrite <- x; clear x.
      rewrite unmark_apply_parameters.
      rewrite unmark_lift.
      now apply head_residuals_ctxjmp.
    + inversion H.
  (* Case: bind. *)
  - assert (leftmost_marked true r1) by
      (eapply leftmost_marked_bind_inversion; eauto).
    assert (redexes_count r1 > 0) by now apply leftmost_marked_count.
    dependent destruction H2.
    destruct a; try discriminate.
    dependent destruction x0.
    destruct b; try discriminate.
    dependent destruction x.
    assert (redexes_count r2 = 0) by lia.
    assert (a2 = b2) by eauto with cps; subst.
    rename b1 into a2, b2 into b.
    replace (bind a1 ts b) with (context_left context_hole ts b a1) by auto.
    replace (bind a2 ts b) with (context_left context_hole ts b a2) by auto.
    do 2 rewrite <- compose_context_is_sound.
    apply IHr1.
    + lia.
    + assumption.
    + apply static_compose_context; auto with cps.
    + rewrite residuals_context_to_env_compose.
      assumption.
Qed.

Lemma head_residuals_inv:
  forall a b,
  head a b ->
  exists s,
  residuals [] (mark a) s (mark b) /\ redexes_count s = 1 /\
    leftmost_marked true s.
Proof.
  destruct 1.
  exists (mark_context r (redexes_bind (mark_context h
    (redexes_jump true #h xs)) ts (mark c))); repeat split.
  - do 2 rewrite <- mark_context_is_sound.
    apply residuals_mark_context with (g := []).
    simpl mark.
    constructor.
    + do 2 rewrite <- mark_context_is_sound; simpl.
      apply residuals_mark_context.
      rewrite mark_apply_parameters_is_sound.
      rewrite mark_lift_is_sound.
      rewrite <- H1.
      constructor.
      rewrite <- residuals_context_to_env_length.
      apply item_insert_head with (k := 0).
      constructor.
    + apply residuals_term.
  - rewrite redexes_count_mark_context; simpl.
    rewrite redexes_count_mark_context; simpl.
    now rewrite redexes_count_mark.
  - apply leftmost_marked_mark_context; auto.
    constructor.
    apply leftmost_marked_mark_context; auto.
    constructor.
Qed.

(* -------------------------------------------------------------------------- *)
(* Merging a set of inner redexes with a head redex. *)

Lemma residuals_mark_leftmost:
  forall g a r b,
  residuals g a r b ->
  leftmost_marked false r ->
  forall s b',
  residuals g b s b' ->
  redexes_count s = 1 ->
  leftmost_marked true s ->
  exists2 t,
  residuals g a t b' & redexes_count t > 0.
Proof.
  induction 1; intros Hr s b' Hs Hc Hl.
  (* Case: bound. *)
  - dependent destruction Hs.
    simpl in Hc; lia.
  (* Case: type. *)
  - dependent destruction Hs.
    simpl in Hc; lia.
  (* Case: jump. *)
  - dependent destruction Hs.
    + apply leftmost_marked_jump_inversion in Hl.
      discriminate.
    + eexists.
      * now constructor.
      * simpl; lia.
  (* Case: mark. *)
  - apply leftmost_marked_jump_inversion in Hr.
    discriminate.
  (* Case: bind. *)
  - dependent destruction Hs.
    assert (leftmost_marked true b4) by
      (eapply leftmost_marked_bind_inversion; eauto).
    assert (redexes_count b4 > 0) by now apply leftmost_marked_count.
    simpl in Hc.
    assert (redexes_count c4 = 0) by lia.
    assert (c3 = c5) by eauto with cps; subst.
    edestruct IHresiduals1 as (t, ?, ?).
    + eapply leftmost_marked_bind_inversion; eauto.
    + eassumption.
    + lia.
    + assumption.
    + exists (redexes_bind t ts c2).
      * now constructor.
      * simpl; lia.
Qed.

Lemma macro_merge:
  inclusion (comp parallel_inner head) parallel.
Proof.
  intros b d ?.
  destruct H as (c, (r, ?, ?), ?).
  (* The head redex in c is a single redex, and it's the leftmost one. *)
  apply head_residuals_inv in H1 as (s, (?, (?, ?))).
  (* As the leftmost redex was not marked in r, we may mark it in there and
     perform everything at once. *)
  edestruct residuals_mark_leftmost with (a := mark b) (r := r) as (t, ?, ?);
    eauto.
  now exists t.
Qed.

Lemma macro_split:
  inclusion parallel (comp rt(head) parallel_inner).
Proof.
  intros b c ?.
  destruct H as (r, ?, ?).
  clear H0.
  generalize dependent c.
  generalize dependent b.
  (* Again, proceed by induction on the maximum development length. *)
  induction (finite_development r) using SN_ind.
  clear s; rename x into r, H2 into IH.
  intros b c ?.
  (* Is the leftmost redex marked? *)
  destruct leftmost_marked_dec with r.
  (* It isn't, so there's nothing to postpone: this is an inner step already. *)
  - exists b.
    + apply rt_refl.
    + now exists r.
  (* It is, so we start by performing it, and then proceed by induction. *)
  - destruct leftmost_marked_pick_true with r as (s, (?, (?, ?))); auto.
    (* Since s is a subset of r, we can reduce it on r. *)
    assert (exists rs, residuals [] r s rs) as (rs, ?) by eauto 7 with cps.
    (* Similarly, it's compatible with b, thus we may reduce it in there. *)
    assert (exists d, residuals [] (mark b) s d) as (d, ?) by eauto 9 with cps.
    (* As b has no marks, d can't possibly have marks as well. *)
    rewrite mark_unmark_is_sound with d in H5 by eauto with cps.
    (* We can reduce the remaining redexes and reach c from there. *)
    assert (residuals [] (mark (unmark d)) rs (mark c)).
    + eapply partial_development; eauto with cps.
    + (* As s has a single mark, which is the leftmost one, this is a head
         step. *)
      assert (head (context_hole b) (context_hole (unmark d))).
      * apply head_residuals with (r := s); auto with cps.
      * simpl in H7.
        destruct IH with (y := rs) (b := unmark d) (c := c) as (z, ?, ?); auto.
        -- apply t_step.
           apply development_mk with s; auto.
           lia.
        -- exists z; auto.
           apply rt_trans with (unmark d); auto with cps.
Qed.

(* TODO: move and generalize this (Accattoli's method) to the abstract rewriting
   file, and then just use it here. *)

Theorem factorization:
  inclusion rt(beta) (comp rt(head) rt(inner)).
Proof.
  assert (inclusion rt(union head parallel_inner)
    (comp rt(head) rt(parallel_inner))).
  - apply local_postponement.
    unfold postpones, inclusion; intros.
    destruct macro_split with x y as (z, ?, ?).
    + apply macro_merge; auto.
    + exists z; auto with cps.
  - unfold inclusion; intros.
    destruct H with x y as (z, ?, ?).
    + clear H.
      induction H0; eauto with cps.
      apply parallel_beta in H.
      apply macro_split in H.
      destruct H as (z, ?, ?).
      apply rt_trans with z.
      * clear H0 y.
        induction H; eauto with cps.
      * auto with cps.
    + apply rt_inner_and_rt_parallel_inner_are_equivalent in H2.
      eauto with cps.
Qed.

Corollary rt_beta_characterization:
  same_relation rt(beta) (comp rt(head) rt(inner)).
Proof.
  split.
  - apply factorization.
  - intros x z ?.
    (* Clearly true. *)
    destruct H as (y, ?, ?).
    apply rt_trans with y.
    + clear H0 z.
      induction H; eauto with cps.
    + clear H x.
      induction H0; eauto with cps.
Qed.
