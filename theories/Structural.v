(******************************************************************************)
(*   Copyright (c) 2019--2023 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Relations.
Require Import Local.Prelude.
Require Import Local.Syntax.
Require Import Local.AbstractRewriting.
Require Import Local.Context.
Require Import Local.Equational.
Require Import Local.Reduction.
Require Import Local.Confluence.
Require Import Local.Conservation.

Inductive struct: relation pseudoterm :=
  | struct_float_left:
    FLOAT_LEFT struct
  | struct_float_right:
    FLOAT_RIGHT struct
  | struct_bind_left:
    LEFT struct
  | struct_bind_right:
    RIGHT struct.

Require Import Lia.
Require Import Arith.
Require Import Equality.
Require Import Local.Substitution.
Require Import Local.Metatheory.

Global Hint Constructors struct: cps.

(* -------------------------------------------------------------------------- *)
(** ** Basic properties of the structural relation. *)

(* A structural step may only relate two [bind]s. *)

Lemma struct_inversion_left:
  forall b c,
  struct b c ->
  exists b1 ts b2,
  b = bind b1 ts b2.
Proof.
  destruct 1; eauto.
Qed.

Lemma struct_inversion_right:
  forall b c,
  struct b c ->
  exists c1 ts c2,
  c = bind c1 ts c2.
Proof.
  destruct 1; eauto.
Qed.

Lemma struct_context:
  forall b c,
  struct b c ->
  forall h: context,
  struct (h b) (h c).
Proof.
  induction h; simpl.
  - assumption.
  - now apply struct_bind_left.
  - now apply struct_bind_right.
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Auxiliary results about lists of types. *)

Lemma struct_not_free_list_lift:
  forall ms n k i,
  not_free_list NEGATION n ms ->
  k > n ->
  not_free_list NEGATION n (traverse_list (lift i) k ms).
Proof.
  induction ms; simpl; intros.
  - constructor.
  - dependent destruction H.
    simpl in H.
    rewrite traverse_list_length.
    constructor.
    + simpl.
      rewrite traverse_list_length.
      apply lifting_over_n_preserves_not_free_n; auto.
      lia.
    + apply IHms; auto.
Qed.

Lemma struct_not_free_list_subst:
  forall ms n k y,
  not_free_list NEGATION n ms ->
  k > n ->
  not_free_list NEGATION n (traverse_list (subst y) k ms).
Proof.
  induction ms; simpl; intros.
  - constructor.
  - dependent destruction H.
    simpl in H.
    rewrite traverse_list_length.
    constructor.
    + simpl.
      rewrite traverse_list_length.
      apply substing_over_n_preserves_not_free_n; auto.
      lia.
    + apply IHms; auto.
Qed.

Lemma struct_traverse_list_lift_lift:
  forall (ns: list pseudoterm) i k j,
  traverse_list (lift i) (k + j) (traverse_list (lift j) 0 ns) =
    traverse_list (lift j) 0 (traverse_list (lift i) k ns).
Proof.
  induction ns; simpl; intros.
  - reflexivity.
  - repeat rewrite traverse_list_length.
    f_equal.
    + rewrite lift_lift_permutation with (e := a) (i := j) (j := i)
        (k := length ns + 0) (l := length ns + k) by lia.
      f_equal; lia.
    + apply IHns.
Qed.

Lemma struct_traverse_list_subst_lift:
  forall (ns: list pseudoterm) y k j,
  traverse_list (subst y) (k + j) (traverse_list (lift j) 0 ns) =
    traverse_list (lift j) 0 (traverse_list (subst y) k ns).
Proof.
  induction ns; simpl; intros.
  - reflexivity.
  - repeat rewrite traverse_list_length.
    f_equal.
    + rewrite lift_and_subst_commute with (e := a) (i := j) (y := y)
        (k := length ns + 0) (p := length ns + k) by lia.
      f_equal; lia.
    + apply IHns.
Qed.

Lemma struct_traverse_list_lift_remove_binding:
  forall ms: list pseudoterm,
  not_free_list NEGATION 0 ms ->
  forall i k,
  traverse_list (lift i) k (traverse_list remove_binding 0 ms) =
    traverse_list remove_binding 0 (traverse_list (lift i) (S k) ms).
Proof.
  induction ms; simpl; intros.
  - reflexivity.
  - dependent destruction H.
    simpl in H.
    rewrite Nat.add_0_r in H.
    repeat rewrite traverse_list_length.
    f_equal.
    + rewrite Nat.add_0_r.
      unfold remove_binding.
      rewrite lift_preserved_by_useless_subst with (e := a) (i := i)
        (p := length ms) (k := k) (x := bound 0) by assumption.
      f_equal; lia.
    + now apply IHms.
Qed.

Lemma struct_traverse_list_subst_remove_binding:
  forall ms: list pseudoterm,
  not_free_list NEGATION 0 ms ->
  forall y k,
  traverse_list (subst y) k (traverse_list remove_binding 0 ms) =
    traverse_list remove_binding 0 (traverse_list (subst y) (S k) ms).
Proof.
  induction ms; simpl; intros.
  - reflexivity.
  - dependent destruction H.
    simpl in H.
    rewrite Nat.add_0_r in H.
    repeat rewrite traverse_list_length.
    f_equal.
    + rewrite Nat.add_0_r.
      unfold remove_binding.
      rewrite subst_preserved_by_useless_subst with (e := a) (y := y)
        (p := length ms) (k := k) (x := bound 0) by assumption.
      f_equal; lia.
    + now apply IHms.
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Helper constructors. *)

Lemma struct_float_left_helper:
  forall b ms m ns n x1 x2 x3 x4 x5,
  not_free (length ms) m ->
  not_free_list NEGATION 0 ms ->
  x1 = switch_bindings 0 b ->
  x2 = traverse_list (lift 1) 0 ns ->
  x3 = lift 1 (length ns) n ->
  x4 = traverse_list remove_binding 0 ms ->
  x5 = remove_binding (length ms) m ->
  struct (bind (bind b ms m) ns n) (bind (bind x1 x2 x3) x4 x5).
Proof.
  intros; subst.
  now apply struct_float_left.
Qed.

Lemma struct_float_right_helper:
  forall b ms m ns n x1 x2 x3 x4 x5,
  not_free 1 b ->
  not_free_list NEGATION 0 ms ->
  x1 = remove_binding 0 (switch_bindings 0 b) ->
  x2 = traverse_list remove_binding 0 ms ->
  x3 = right_cycle (length ms) 0 m ->
  x4 = traverse_list (lift (length ms)) 0 ns ->
  x5 = lift (length ms) (length ns) n ->
  struct (bind (bind b ms m) ns n) (bind x1 x2 (bind x3 x4 x5)).
Proof.
  intros; subst.
  now apply struct_float_right.
Qed.

(* -------------------------------------------------------------------------- *)
(** ** The structural relation is closed under lifting and substitution. *)

Lemma struct_lift:
  forall a b,
  struct a b ->
  forall i k,
  struct (lift i k a) (lift i k b).
Proof.
  induction 1; intros.
  (* Case: float left. *)
  - repeat rewrite lift_distributes_over_bind.
    repeat rewrite traverse_list_length.
    apply struct_float_left_helper.
    + rewrite traverse_list_length.
      apply lifting_over_n_preserves_not_free_n; auto.
      lia.
    + apply struct_not_free_list_lift; auto.
      lia.
    + now rewrite lift_and_switch_bindings_commute.
    + replace (S k) with (k + 1) by lia.
      apply struct_traverse_list_lift_lift.
    + rewrite traverse_list_length.
      rewrite lift_lift_permutation with (e := n) (i := 1) (j := i)
        (k := length ns) (l := k + length ns) by lia.
      f_equal; lia.
    + rewrite struct_traverse_list_lift_remove_binding; auto.
    + rewrite traverse_list_length.
      unfold remove_binding.
      replace (k + length ms) with (length ms + k) by lia.
      replace (S k + length ms) with (length ms + S k) by lia.
      rewrite lift_preserved_by_useless_subst by assumption.
      reflexivity.
  (* Case: float right. *)
  - repeat rewrite lift_distributes_over_bind.
    repeat rewrite traverse_list_length.
    apply struct_float_right_helper.
    + apply lifting_over_n_preserves_not_free_n; auto.
      lia.
    + apply struct_not_free_list_lift; auto.
      lia.
    + rewrite remove_closest_binding_and_lift_commute.
      * now rewrite lift_and_switch_bindings_commute.
      * apply not_free_switch_bindings.
        assumption.
    + rewrite struct_traverse_list_lift_remove_binding; auto.
    + rewrite traverse_list_length.
      replace (S (k + length ms)) with (0 + S (k + length ms)) by lia.
      rewrite lift_and_right_cycle_commute by lia.
      f_equal; lia.
    + rewrite traverse_list_length.
      apply struct_traverse_list_lift_lift.
    + repeat rewrite traverse_list_length.
      rewrite lift_lift_permutation with (e := n) (i := length ms) (j := i)
        (k := length ns) (l := k + length ns) by lia.
      f_equal; lia.
  (* Case: congruence on the left. *)
  - repeat rewrite lift_distributes_over_bind.
    apply struct_bind_left.
    apply IHstruct.
  (* Case: congruence on the right. *)
  - repeat rewrite lift_distributes_over_bind.
    apply struct_bind_right.
    apply IHstruct.
Qed.

Lemma struct_subst:
  forall a b,
  struct a b ->
  forall y k,
  struct (subst y k a) (subst y k b).
Proof.
  induction 1; intros.
  (* Case: float left. *)
  - repeat rewrite subst_distributes_over_bind.
    repeat rewrite traverse_list_length.
    apply struct_float_left_helper.
    + rewrite traverse_list_length.
      apply substing_over_n_preserves_not_free_n; auto.
      lia.
    + apply struct_not_free_list_subst; auto.
      lia.
    + apply subst_and_switch_bindings_commute.
    + replace (S k) with (k + 1) by lia.
      apply struct_traverse_list_subst_lift.
    + rewrite traverse_list_length.
      rewrite lift_and_subst_commute with (e := n) (y := y) (i := 1)
        (k := length ns) (p := k + length ns) by lia.
      f_equal; lia.
    + rewrite struct_traverse_list_subst_remove_binding; auto.
    + rewrite traverse_list_length.
      unfold remove_binding.
      replace (k + length ms) with (length ms + k) by lia.
      replace (S k + length ms) with (length ms + S k) by lia.
      rewrite subst_preserved_by_useless_subst by assumption.
      reflexivity.
  (* Case: float right. *)
  - repeat rewrite subst_distributes_over_bind.
    repeat rewrite traverse_list_length.
    apply struct_float_right_helper.
    + apply substing_over_n_preserves_not_free_n; auto.
      lia.
    + apply struct_not_free_list_subst; auto.
      lia.
    + rewrite remove_closest_binding_and_subst_commute.
      * f_equal.
        apply subst_and_switch_bindings_commute.
      * apply not_free_switch_bindings.
        assumption.
    + rewrite struct_traverse_list_subst_remove_binding; auto.
    + rewrite traverse_list_length.
      replace (S (k + length ms)) with (0 + S (k + length ms)) by lia.
      rewrite subst_and_right_cycle_commute by lia.
      f_equal; lia.
    + rewrite traverse_list_length.
      apply struct_traverse_list_subst_lift.
    + repeat rewrite traverse_list_length.
      rewrite lift_and_subst_commute with (e := n) (y := y) (i := length ms)
        (k := length ns) (p := k + length ns) by lia.
      f_equal; lia.
  (* Case: congruence on the left. *)
  - repeat rewrite subst_distributes_over_bind.
    apply struct_bind_left.
    apply IHstruct.
  (* Case: congruence on the right. *)
  - repeat rewrite subst_distributes_over_bind.
    apply struct_bind_right.
    apply IHstruct.
Qed.

Lemma struct_apply_parameters:
  forall xs k a b,
  struct a b ->
  struct (apply_parameters xs k a) (apply_parameters xs k b).
Proof.
  induction xs; intros.
  - now do 2 rewrite apply_parameters_nil.
  - do 2 rewrite apply_parameters_cons.
    apply struct_subst.
    now apply IHxs.
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Renamings which are irrelevant for a term. *)

Lemma struct_switch_bindings_bound_gt:
  forall j k,
  k > S j ->
  switch_bindings j (bound k) = bound k.
Proof.
  intros.
  rewrite switch_bindings_characterization.
  rewrite lift_bound_ge by lia.
  rewrite subst_bound_gt by lia.
  f_equal; lia.
Qed.

Lemma struct_switch_bindings_lift:
  forall (c: pseudoterm) i p j,
  p <= j ->
  S j < p + i ->
  switch_bindings j (lift i p c) = lift i p c.
Proof.
  intros.
  rewrite switch_bindings_characterization.
  rewrite lift_lift_simplification by lia.
  replace (1 + i) with (S i) by lia.
  rewrite subst_lift_simplification by lia.
  reflexivity.
Qed.

Lemma struct_right_cycle_bound_gt:
  forall n j k,
  k > j + n ->
  right_cycle n j (bound k) = bound k.
Proof.
  induction n; intros.
  - apply right_cycle_zero_e_equals_e.
  - rewrite <- right_cycle_switch_bindings_simplification.
    rewrite struct_switch_bindings_bound_gt by lia.
    apply IHn; lia.
Qed.

Lemma struct_right_cycle_lift:
  forall (c: pseudoterm) n i p j,
  p <= j ->
  j + n < p + i ->
  right_cycle n j (lift i p c) = lift i p c.
Proof.
  induction n; intros.
  - apply right_cycle_zero_e_equals_e.
  - rewrite <- right_cycle_switch_bindings_simplification.
    rewrite struct_switch_bindings_lift by lia.
    apply IHn; lia.
Qed.

Lemma struct_switch_bindings_distributes_over_apply_parameters:
  forall (xs: list pseudoterm) (e: pseudoterm) j,
  switch_bindings j (apply_parameters xs 0 e) =
    apply_parameters (map (switch_bindings j) xs) 0
      (switch_bindings (length xs + j) e).
Proof.
  intros.
  rewrite switch_bindings_characterization.
  rewrite lift_distributes_over_apply_parameters.
  rewrite subst_distributes_over_apply_parameters.
  rewrite map_length.
  rewrite map_map.
  f_equal.
  - f_equal.
    apply map_ext; intros.
    symmetry.
    apply switch_bindings_characterization.
  - rewrite switch_bindings_characterization.
    f_equal; f_equal; lia.
Qed.

Lemma struct_right_cycle_distributes_over_apply_parameters:
  forall n (xs: list pseudoterm) (e: pseudoterm) j,
  right_cycle n j (apply_parameters xs 0 e) =
    apply_parameters (map (right_cycle n j) xs) 0
      (right_cycle n (length xs + j) e).
Proof.
  induction n; intros.
  - rewrite right_cycle_zero_e_equals_e.
    rewrite right_cycle_zero_e_equals_e.
    f_equal.
    f_equal.
    rewrite <- map_id at 1.
    apply map_ext; intros.
    symmetry.
    apply right_cycle_zero_e_equals_e.
  - rewrite <- right_cycle_switch_bindings_simplification.
    rewrite struct_switch_bindings_distributes_over_apply_parameters.
    rewrite IHn.
    rewrite map_length.
    rewrite map_map.
    f_equal.
    + f_equal.
      apply map_ext; intros.
      apply right_cycle_switch_bindings_simplification.
    + replace (length xs + (j + n)) with (length xs + j + n) by lia.
      apply right_cycle_switch_bindings_simplification.
Qed.

Lemma struct_plug_lift:
  forall (xs: list pseudoterm) (c: pseudoterm) k i j,
  j <= k ->
  lift i j (apply_parameters xs 0 (lift (S k) (length xs) c)) =
    apply_parameters (map (lift i j) xs) 0 (lift (S (k + i)) (length xs) c).
Proof.
  intros.
  rewrite lift_distributes_over_apply_parameters.
  f_equal.
  rewrite lift_lift_simplification by lia.
  f_equal; lia.
Qed.

Lemma struct_plug_subst:
  forall (xs: list pseudoterm) (c: pseudoterm) k y j,
  j <= k ->
  subst y j (apply_parameters xs 0 (lift (S (S k)) (length xs) c)) =
    apply_parameters (map (subst y j) xs) 0 (lift (S k) (length xs) c).
Proof.
  intros.
  rewrite subst_distributes_over_apply_parameters.
  f_equal.
  rewrite subst_lift_simplification by lia.
  reflexivity.
Qed.

Lemma struct_plug_switch_bindings:
  forall (xs: list pseudoterm) (c: pseudoterm) k j,
  j < k ->
  switch_bindings j (apply_parameters xs 0 (lift (S k) (length xs) c)) =
    apply_parameters (map (switch_bindings j) xs) 0 (lift (S k) (length xs) c).
Proof.
  intros.
  rewrite struct_switch_bindings_distributes_over_apply_parameters.
  f_equal.
  apply struct_switch_bindings_lift; lia.
Qed.

Lemma struct_plug_right_cycle:
  forall (xs: list pseudoterm) (c: pseudoterm) k n j,
  j + n <= k ->
  right_cycle n j (apply_parameters xs 0 (lift (S k) (length xs) c)) =
    apply_parameters (map (right_cycle n j) xs) 0 (lift (S k) (length xs) c).
Proof.
  intros.
  rewrite struct_right_cycle_distributes_over_apply_parameters.
  f_equal.
  apply struct_right_cycle_lift; lia.
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Floating is not a strong parallel bisimulation. *)

(* The natural attempt at proving that [struct] preserves strong normalization
   is to feed [Conservation.preservation_technique] with the two commutation
   diagrams it asks for. This does NOT work: the first of those two diagrams is
   refutable, and we show so below.

   The obstruction is the (FLOAT_RIGHT) rule. Take

     b = (L { M }) { N }

   where L jumps to M, and N is used inside of M (so that (FLOAT_LEFT) is not
   applicable). Since L does not mention N, (FLOAT_RIGHT) rewrites b into

     d = L { M { N } }.

   Now, performing the jump from L to M on the left-hand side copies M alone
   into L, keeping the single binder for N on the outside; performing the very
   same jump on the right-hand side instead copies the whole of M { N } into L,
   which duplicates the binder for N. The two results are no longer related by
   floating: no sequence of (FLOAT_LEFT)/(FLOAT_RIGHT) steps can duplicate a
   binder. (Morally, one would need (DISTR) there, and (DISTR) is exactly the
   law that is known to fail this technique.)

   Concretely, we take L = M = k<>, N = j<> and no parameters at all. *)

Local Notation cex_b :=
  (bind (bind (jump 0 nil) nil (jump 0 nil)) nil (jump 3 nil)).

Local Notation cex_c :=
  (bind (bind (jump 1 nil) nil (jump 0 nil)) nil (jump 3 nil)).

Local Notation cex_d :=
  (bind (jump 0 nil) nil (bind (jump 0 nil) nil (jump 3 nil))).

(* The source term floats to the right. *)

Lemma struct_cex_float:
  struct cex_b cex_d.
Proof.
  apply struct_float_right_helper with (b := jump 0 nil) (ms := nil)
    (m := jump 0 nil) (ns := nil) (n := jump 3 nil).
  - repeat constructor; lia.
  - constructor.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

(* The source term also performs a jump: the (recursive) jump inside of L, which
   points to the binder for M. *)

Lemma struct_cex_beta:
  beta cex_b cex_c.
Proof.
  apply beta_bind_left.
  replace (bind (jump 1 nil) nil (jump 0 nil)) with
    (bind (apply_parameters nil 0
      (lift 1 (length (@nil pseudoterm)) (jump 0 nil))) nil (jump 0 nil)).
  - apply beta_recjmp; reflexivity.
  - vm_compute; reflexivity.
Qed.

(* The term we reach in there admits no structural step at all: neither float is
   applicable (M mentions the binder for N, and L mentions it as well after the
   jump has been performed), and there are no proper subterms to recurse on. *)

Lemma struct_cex_normal:
  forall e,
  ~struct cex_c e.
Proof.
  intros e ?.
  dependent destruction H.
  - dependent destruction H.
    dependent destruction H.
    now apply H.
  - dependent destruction H.
    dependent destruction H.
    now apply H.
  - dependent destruction H.
    + apply struct_inversion_left in H.
      destruct H as (x1, (x2, (x3, ?))).
      discriminate.
    + apply struct_inversion_left in H.
      destruct H as (x1, (x2, (x3, ?))).
      discriminate.
  - apply struct_inversion_left in H.
    destruct H as (x1, (x2, (x3, ?))).
    discriminate.
Qed.

Lemma struct_cex_rt_normal:
  forall e,
  rt(struct) cex_c e -> e = cex_c.
Proof.
  intros e ?.
  apply clos_rt_rt1n_iff in H.
  destruct H.
  - reflexivity.
  - exfalso.
    now apply struct_cex_normal with y.
Qed.

(* On the other hand, the floated term can't reach it: performing the very same
   jump in there will duplicate the binder for N, and residuals can't turn a
   [bind] into a [jump]. *)

Lemma struct_cex_not_parallel:
  ~parallel cex_d cex_c.
Proof.
  intros (r, ?, ?).
  simpl in H.
  dependent destruction H.
  dependent destruction H0.
Qed.

(* REFUTATION. The first commutation diagram required by the preservation
   technique of [Conservation.v] is false for [struct]. *)

Local Goal
  (diagram parallel struct rt(struct) parallel) -> False.
Proof.
  intros H.
  destruct H with cex_b cex_c cex_d as (w, ?, ?).
  - apply parallel_beta.
    apply struct_cex_beta.
  - apply struct_cex_float.
  - apply struct_cex_rt_normal in H0; subst.
    now apply struct_cex_not_parallel.
Qed.

(* Verbatim-ness: the proposition refuted right above is literally the first
   hypothesis of [Conservation.preservation_technique] once instantiated at our
   [struct] relation, as witnessed by the following ascription. *)

Check (preservation_technique struct:
  diagram parallel struct rt(struct) parallel ->
  diagram parallel (transp struct) rt(transp struct) parallel ->
  forall b, SN beta b -> forall c, rst(struct) b c -> SN beta c).

(* -------------------------------------------------------------------------- *)
(** ** Floating can't be simulated by jumping either. *)

(* Reduction never changes the shape of a [bind] node. *)

Lemma struct_cex_beta_shape:
  forall b ts c e,
  beta (bind b ts c) e ->
  exists b' c',
  e = bind b' ts c' /\ rt(beta) c c'.
Proof.
  intros.
  dependent destruction H.
  - do 2 eexists; split; eauto with cps.
  - do 2 eexists; split; eauto with cps.
  - do 2 eexists; split; eauto with cps.
Qed.

Lemma struct_cex_rt_beta_shape:
  forall x e,
  rt(beta) x e ->
  forall b ts c,
  x = bind b ts c ->
  exists b' c',
  e = bind b' ts c' /\ rt(beta) c c'.
Proof.
  intros x e ?.
  apply clos_rt_rt1n_iff in H.
  induction H as [ | x y z ? ? IH ]; intros.
  - subst.
    do 2 eexists; split; eauto with cps.
  - subst.
    edestruct struct_cex_beta_shape as (b', (c', (?, ?))); eauto; subst.
    edestruct IH as (b'', (c'', (?, ?))); eauto; subst.
    do 2 eexists; split.
    + reflexivity.
    + eauto with cps.
Qed.

Lemma struct_cex_rt_beta_shape_bind:
  forall b ts c e,
  rt(beta) (bind b ts c) e ->
  exists b' c',
  e = bind b' ts c' /\ rt(beta) c c'.
Proof.
  intros.
  eapply struct_cex_rt_beta_shape; eauto.
Qed.

(* REFUTATION. Floating is not a simulation for jumping, not even up to floating
   and not even allowing for arbitrarily many jumps on the other side. This rules
   out the whole family of techniques which try to keep [struct] (or, indeed,
   [rt(struct)]) as an invariant while chasing reduction steps. *)

Local Goal
  (forall b c,
   struct b c ->
   forall d,
   beta b d ->
   exists2 e,
   rt(struct) d e & rt(beta) c e) -> False.
Proof.
  intros H.
  destruct H with cex_b cex_d cex_c as (e, ?, ?).
  - apply struct_cex_float.
  - apply struct_cex_beta.
  - apply struct_cex_rt_normal in H0; subst.
    edestruct struct_cex_rt_beta_shape_bind as (b', (c', (?, ?))); eauto.
    dependent destruction H0.
    edestruct struct_cex_rt_beta_shape_bind as (b'', (c'', (?, ?))); eauto.
    discriminate.
Qed.

Lemma struct_cex_no_predecessor:
  forall e,
  ~struct e cex_c.
Proof.
  intros e ?.
  dependent destruction H.
  (* Case: float left; the continuation of the inner bind is a lifted term, so
     it can't possibly mention the closest binder. *)
  - destruct ns; try discriminate.
    simpl in x2.
    assert (not_free 0 (lift 1 0 n)) as ?H.
    + apply lifting_more_than_n_makes_not_free_n; lia.
    + rewrite x2 in H1.
      dependent destruction H1.
      dependent destruction H1.
      now apply H1.
  (* Case: congruence on the left. *)
  - dependent destruction H;
    apply struct_inversion_right in H;
    destruct H as (y1, (y2, (y3, ?)));
    discriminate.
  (* Case: congruence on the right. *)
  - apply struct_inversion_right in H.
    destruct H as (y1, (y2, (y3, ?))).
    discriminate.
Qed.

(* In fact, the term we reach is isolated: it is not related to anything else by
   the equivalence closure of the structural relation. *)

Lemma struct_cex_rst_normal:
  forall e,
  rst(struct) cex_c e -> e = cex_c.
Proof.
  intros e ?.
  apply clos_rst_rst1n_iff in H.
  destruct H.
  - reflexivity.
  - exfalso.
    destruct H.
    + now apply struct_cex_normal with y.
    + now apply struct_cex_no_predecessor with y.
Qed.

(* REFUTATION. Since the above is isolated, taking the equivalence closure of
   the structural relation, rather than its reflexive transitive closure, in the
   commutation diagram does not help: this statement is strictly stronger than
   the one refuted above. *)

Local Goal
  (diagram parallel struct rst(struct) parallel) -> False.
Proof.
  intros H.
  destruct H with cex_b cex_c cex_d as (w, ?, ?).
  - apply parallel_beta.
    apply struct_cex_beta.
  - apply struct_cex_float.
  - apply struct_cex_rst_normal in H0; subst.
    now apply struct_cex_not_parallel.
Qed.

(* REFUTATION. Likewise for the simulation property. *)

Local Goal
  (forall b c,
   struct b c ->
   forall d,
   beta b d ->
   exists2 e,
   rst(struct) d e & rt(beta) c e) -> False.
Proof.
  intros H.
  destruct H with cex_b cex_d cex_c as (e, ?, ?).
  - apply struct_cex_float.
  - apply struct_cex_beta.
  - apply struct_cex_rst_normal in H0; subst.
    edestruct struct_cex_rt_beta_shape_bind as (b', (c', (?, ?))); eauto.
    dependent destruction H0.
    edestruct struct_cex_rt_beta_shape_bind as (b'', (c'', (?, ?))); eauto.
    discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Congruence for the closures of the structural relation. *)

Lemma rt_struct_context:
  forall b c,
  rt(struct) b c ->
  forall h: context,
  rt(struct) (h b) (h c).
Proof.
  induction 1; intros.
  - apply rt_step.
    now apply struct_context.
  - apply rt_refl.
  - now apply rt_trans with (h y).
Qed.

Lemma rst_struct_context:
  forall b c,
  rst(struct) b c ->
  forall h: context,
  rst(struct) (h b) (h c).
Proof.
  induction 1; intros.
  - apply rst_step.
    now apply struct_context.
  - apply rst_refl.
  - now apply rst_sym.
  - now apply rst_trans with (h y).
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Floating preserves the size of a term. *)

(* This is the conceptual reason why the refutations above work: a structural
   step merely rearranges the components of a term, so it can never account for
   the duplication of a binder which a jump may perform. *)

Lemma struct_size_lift:
  forall e i k,
  size (lift i k e) = size e.
Proof.
  induction e; intros.
  - destruct (le_gt_dec k n).
    + now rewrite lift_bound_ge by lia.
    + now rewrite lift_bound_lt by lia.
  - now rewrite lift_distributes_over_type.
  - now rewrite lift_distributes_over_jump.
  - rewrite lift_distributes_over_bind; simpl.
    now rewrite IHe1, IHe2.
Qed.

Lemma struct_size_subst_bound:
  forall e x k,
  size (subst (bound x) k e) = size e.
Proof.
  induction e; intros.
  - destruct (lt_eq_lt_dec k n) as [ [ ? | ? ] | ? ].
    + now rewrite subst_bound_gt by lia.
    + rewrite subst_bound_eq by lia.
      now rewrite struct_size_lift.
    + now rewrite subst_bound_lt by lia.
  - now rewrite subst_distributes_over_type.
  - now rewrite subst_distributes_over_jump.
  - rewrite subst_distributes_over_bind; simpl.
    now rewrite IHe1, IHe2.
Qed.

Lemma struct_size_switch_bindings:
  forall e k,
  size (switch_bindings k e) = size e.
Proof.
  intros.
  rewrite switch_bindings_characterization.
  rewrite struct_size_subst_bound.
  apply struct_size_lift.
Qed.

Lemma struct_size_remove_binding:
  forall e k,
  size (remove_binding k e) = size e.
Proof.
  intros.
  apply struct_size_subst_bound.
Qed.

Lemma struct_size_right_cycle:
  forall n e k,
  size (right_cycle n k e) = size e.
Proof.
  induction n; intros.
  - now rewrite right_cycle_zero_e_equals_e.
  - rewrite <- right_cycle_switch_bindings_simplification.
    rewrite IHn.
    apply struct_size_switch_bindings.
Qed.

Lemma struct_size:
  forall b c,
  struct b c ->
  size b = size c.
Proof.
  induction 1; simpl.
  - rewrite struct_size_switch_bindings.
    rewrite struct_size_lift.
    rewrite struct_size_remove_binding.
    lia.
  - rewrite struct_size_remove_binding.
    rewrite struct_size_switch_bindings.
    rewrite struct_size_right_cycle.
    rewrite struct_size_lift.
    lia.
  - lia.
  - lia.
Qed.

Lemma rst_struct_size:
  forall b c,
  rst(struct) b c ->
  size b = size c.
Proof.
  induction 1.
  - now apply struct_size.
  - reflexivity.
  - now symmetry.
  - now transitivity (size y).
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Summary of the negative results. *)

(* For ease of reference: floating is not a strong bisimulation for parallel
   reduction, hence the preservation technique of [Conservation.v] simply does
   not apply to it. Note this is stated with the equivalence closure, so it also
   rules out the reflexive transitive closure which the technique asks for. *)

Theorem struct_is_not_a_parallel_bisimulation:
  ~diagram parallel struct rst(struct) parallel.
Proof.
  intros H.
  destruct H with cex_b cex_c cex_d as (w, ?, ?).
  - apply parallel_beta.
    apply struct_cex_beta.
  - apply struct_cex_float.
  - apply struct_cex_rst_normal in H0; subst.
    now apply struct_cex_not_parallel.
Qed.

(* Similarly, floating is not a simulation for jump reduction, not even up to
   floating and not even allowing for arbitrarily many jumps. *)

Theorem struct_is_not_a_beta_simulation:
  ~(forall b c,
    struct b c ->
    forall d,
    beta b d ->
    exists2 e,
    rst(struct) d e & rt(beta) c e).
Proof.
  intros H.
  destruct H with cex_b cex_d cex_c as (e, ?, ?).
  - apply struct_cex_float.
  - apply struct_cex_beta.
  - apply struct_cex_rst_normal in H0; subst.
    edestruct struct_cex_rt_beta_shape_bind as (b', (c', (?, ?))); eauto.
    dependent destruction H0.
    edestruct struct_cex_rt_beta_shape_bind as (b'', (c'', (?, ?))); eauto.
    discriminate.
Qed.
