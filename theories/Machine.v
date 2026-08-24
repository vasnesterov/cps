(******************************************************************************)
(*   Copyright (c) 2019--2025 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import Arith.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.Syntax.
Require Import Local.Metatheory.
Require Import Local.AbstractRewriting.
Require Import Local.Context.
Require Import Local.Reduction.
Require Import Local.Equational.
Require Import Local.Observational.

Import ListNotations.

(* A runtime value, which is either a continuation closure, a suspended
   computation, or undefined. *)

Inductive value: Set :=
  (* We don't really need this in the named setting, but it's surely useful in
     the de Bruijn setting! With this we can propagate that a variable has been
     substituted by a free variable. *)
  | value_undefined
  (* We have higher-order terms in this formalization, so we may have suspended
     computations; these, however, will never appear in pseudoterms which are
     proper terms. *)
  | value_suspend (p: list value) (c: pseudoterm)
  (* Continuations in memory. *)
  | value_closure (p: list value) (ts: list pseudoterm) (c: pseudoterm).

Local Notation U := value_undefined.

Local Notation "< r ; \ ts : c >" :=
  (value_closure r ts c) (only printing, format "< r ;  \ ts :  c >").

(* A heap is a named list (like an environment) associating names to runtime
   values. It is called an environment by both Appel and Kennedy. *)

Definition heap: Set :=
  list value.

(* A configuration is just a tuple of a command and a heap, which is what the
   machine semantics reasons about. *)

Definition configuration: Set :=
  pseudoterm * heap.

(* Given a heap s, we may write s(x) to get the value of x in it. Ideally, x
   should just be a de Bruijn index, which would have an obvious meaning, but
   I've messed things up. *)

Definition heap_get (x: pseudoterm) (r: heap): value :=
  (* As of now, there are no constants or values... however, our structure
     allows for higher-order terms, and, if this is the case, we should thunk
     our computations with this heap for later use. TODO: add constants. *)
  match x with
  | bound n =>
    nth n r U
  | jump _ _ =>
    value_suspend r x
  | bind _ _ _ =>
    value_suspend r x
  | _ =>
    (* ...so simply ignore those. *)
    U
  end.

(* This definition is denoted as (s, ys = r(xs)), i.e., we are extending a heap
   s by naming values ys as what xs mean in the heap r. So, if some x is not
   defined in r, then accordingly y won't be defined in the resulting heap.

   Please note that parameters are written from right to left, but arguments to
   jumps are written from left to write! *)

Definition heap_append (xs: list pseudoterm) (r s: heap): heap :=
  fold_right (fun x acc => heap_get x r :: acc) s xs.

(* A predicate that says that a configuration has successfully reached it's
   final point, and that it won't reduce any further. This is signaled by a
   command that jumps to a variable that's not in the heap (i.e., a free
   variable). *)

Definition configuration_final (c: configuration): Prop :=
  exists k xs r,
  c = (jump (bound k) xs, r) /\ nth k r U = U.

(* Big-step abstract machine semantics for the CPS-calculus. This was derived
   directly from Kennedy's paper, slightly adapting it to use any free variable
   as a signal of termination rather than using a distinguished "halt". This
   represents the trace of an interpreter as the one in Appel's book (see
   Chapter 3), also similar to what's being done in the CertiCoq project. This
   is meant to be an "implementation-friendly" semantics. *)

Inductive big: configuration -> Prop :=
  (*
      r(k) is undefined
    --------------------- (M-HALT)
        (k<xs>, r) \/
  *)
  | big_halt:
    forall k xs r,
    nth k r U = U ->
    big (jump k xs, r)

  (*
      r(k) = <s, \ys.c>       <c, s, ys = r(xs)> \/
    ------------------------------------------------- (M-JUMP)
                       <k<xs>, r> \/
  *)
  | big_jump:
    forall r s c k xs ts,
    item (value_closure s ts c) r k ->
    length xs = length ts ->
    big (c, heap_append xs r s) ->
    big (jump k xs, r)

  (*
      <b, r, k = <r, \ys.c>> \/
    ----------------------------- (M-BIND)
       <b { k<ys> = c }, r> \/
  *)
  | big_bind:
    forall b ts c r,
    big (b, value_closure r ts c :: r) ->
    big (bind b ts c, r)

  (*
    TODO: how to properly describe this hacky rule? This should only be needed
    in case we're working with higher-order terms. This rule should, however,
    fix the dissonance between proper terms and higher-order pseudoterms.
  *)
  | big_high:
    forall r s c k,
    item (value_suspend s c) r k ->
    big (c, s) ->
    big (bound k, r).

(* Quick test! *)

Local Goal
  big (ex1, []) (* 3 *).
Proof.
  unfold ex1.
  do 2 apply big_bind.
  eapply big_jump.
  - constructor.
    constructor.
  - simpl.
    reflexivity.
  - simpl.
    eapply big_jump.
    + constructor.
      constructor.
    + simpl.
      reflexivity.
    + simpl.
      eapply big_jump.
      * constructor.
        constructor.
        constructor.
      * simpl.
        reflexivity.
      * apply big_halt.
        simpl; reflexivity.
Qed.

Fixpoint context_to_heap h s: heap :=
  match h with
  | context_hole =>
    s
  | context_left r ts c =>
    context_to_heap r (value_closure s ts c :: s)
  | context_right b ts r =>
    (* We don't really care about this one. *)
    []
  end.

Local Notation C2H := context_to_heap.

Lemma context_to_heap_size:
  forall h,
  static h ->
  forall r,
  exists2 s,
  C2H h r = s ++ r & #h = length s.
Proof.
  induction 1; simpl; intros.
  - exists []; eauto.
  - edestruct IHstatic as (s, ?, ?).
    rewrite H0.
    eexists (s ++ [_]).
    + rewrite <- app_assoc; simpl.
      reflexivity.
    + rewrite app_length; simpl.
      lia.
Qed.

Lemma big_static_context:
  forall h,
  static h ->
  forall c r,
  (* We'll need it both ways! *)
  big (c, C2H h r) <-> big (h c, r).
Proof.
  split; intros.
  (* Case: if. *)
  - generalize dependent r.
    induction H; simpl; intros.
    + assumption.
    + constructor.
      apply IHstatic.
      assumption.
  (* Case: then. *)
  - generalize dependent r.
    induction H; simpl; intros.
    + assumption.
    + dependent destruction H0.
      apply IHstatic.
      assumption.
Qed.

(* -------------------------------------------------------------------------- *)

(* TODO: move this definition somewhere else. I think I've defined this thing
   elsewhere too, also in the wrong place... oh well... *)

Definition eval a n: Prop :=
  comp rt(head) converges a n.

(* This is clearly not a first-order term, but it's valid in our higher-order
   formulation...

   j@0<k@1<>>
   { j<x> =
     x@0 }

   And I expect that eval will reach a normal form, halting at k... *)

Example ohno: pseudoterm :=
  bind
    (jump 0 [jump 1 []])
    [base]
    0.

Local Goal
  eval ohno 0.
Proof.
  eexists.
  - constructor.
    unfold ohno.
    replace (bind (jump 0 [jump 1 []]) [base] 0) with
      (context_hole (bind (context_hole (jump 0 [jump 1 []])) [base] 0)); auto.
    constructor.
    + constructor.
    + constructor.
    + reflexivity.
  - simpl.
    vm_compute.
    constructor.
    constructor.
Qed.

Local Goal
  big (ohno, []).
Proof.
  constructor.
  eapply big_jump.
  constructor.
  reflexivity.
  eapply big_high.
  constructor.
  apply big_halt.
  reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)

Class proper (f: nat -> pseudoterm -> pseudoterm): Prop := {
  proper_respects_structure:
    forall x k,
    f k x = traverse f k x;
  proper_preserves_bound:
    forall k n,
    n < k -> f k n = n;
  proper_avoids_capture:
    forall k n,
    f (S k) (S n) = lift 1 0 (f k n)
}.

Global Instance lift_proper: forall i, proper (lift i).
Proof.
  constructor; intros.
  - reflexivity.
  - rewrite lift_bound_lt; try lia.
    reflexivity.
  - destruct (le_gt_dec k n).
    + rewrite lift_bound_ge; try lia.
      rewrite lift_bound_ge; try lia.
      rewrite lift_bound_ge; try lia.
      f_equal; lia.
    + rewrite lift_bound_lt; try lia.
      rewrite lift_bound_lt; try lia.
      rewrite lift_bound_ge; try lia.
      reflexivity.
Qed.

Global Hint Resolve lift_proper: cps.

Global Instance subst_proper: forall x, proper (subst x).
Proof.
  constructor; intros.
  - reflexivity.
  - rewrite subst_bound_lt; try lia.
    reflexivity.
  - destruct (lt_eq_lt_dec k n) as [ [ ? | ? ] | ? ].
    + rewrite subst_bound_gt; try lia.
      rewrite subst_bound_gt; try lia.
      rewrite lift_bound_ge; try lia.
      f_equal; lia.
    + rewrite subst_bound_eq; try lia.
      rewrite subst_bound_eq; try lia.
      rewrite lift_lift_simplification; try lia.
      reflexivity.
    + rewrite subst_bound_lt; try lia.
      rewrite subst_bound_lt; try lia.
      rewrite lift_bound_ge; try lia.
      reflexivity.
Qed.

Global Hint Resolve subst_proper: cps.

Global Instance apply_parameters_proper:
  forall xs, proper (apply_parameters xs).
Proof.
  constructor; intros.
  - reflexivity.
  - rewrite apply_parameters_bound_lt; try lia.
    reflexivity.
  - destruct (le_gt_dec k n).
    + destruct (le_gt_dec (k + length xs) n).
      * rewrite apply_parameters_bound_gt; try lia.
        rewrite apply_parameters_bound_gt; try lia.
        rewrite lift_bound_ge; try lia.
        f_equal; lia.
      * (* TODO: refactor me, please. I'm so tired. *)
        assert (exists x, item x xs (n - k)) as (x, ?).
        apply item_exists.
        lia.
        replace (S n) with (S k + (S n - S k)); try lia.
        rewrite apply_parameters_bound_in with (x := x); try lia.
        replace n with (k + (n - k)); try lia.
        rewrite apply_parameters_bound_in with (x := x); try lia.
        rewrite lift_lift_simplification; try lia.
        reflexivity.
        assumption.
        assumption.
    + rewrite apply_parameters_bound_lt; try lia.
      rewrite apply_parameters_bound_lt; try lia.
      rewrite lift_bound_ge; try lia.
      reflexivity.
Qed.

Global Hint Resolve apply_parameters_proper: cps.

Definition ids (k: nat) (c: pseudoterm): pseudoterm :=
  c.

Global Hint Unfold ids: cps.

Global Instance ids_proper: proper ids.
Proof.
  unfold ids.
  constructor; intros.
  - generalize dependent k.
    induction x using pseudoterm_deepind; simpl; intros.
    + reflexivity.
    + f_equal.
      list induction over H.
    + f_equal; auto.
      list induction over H.
    + f_equal; auto.
      list induction over H.
  - reflexivity.
  - rewrite lift_bound_ge; try lia.
    reflexivity.
Qed.

Global Hint Resolve ids_proper: cps.

Local Goal
  forall f,
  `{proper f} ->
  forall p k n,
  f (p + k) (p + n) = lift p 0 (f k n).
Proof.
  induction p; simpl; intros.
  - rewrite lift_zero_e_equals_e.
    reflexivity.
  - rewrite proper_avoids_capture.
    rewrite IHp.
    rewrite lift_lift_simplification; try lia.
    reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)

Inductive big_at_time: configuration -> nat -> Prop :=
  | big_at_time_halt:
    forall k xs r,
    nth k r U = U ->
    big_at_time (jump k xs, r) 0
  | big_at_time_jump:
    forall r s c k xs ts t,
    item (value_closure s ts c) r k ->
    length xs = length ts ->
    big_at_time (c, heap_append xs r s) t ->
    big_at_time (jump k xs, r) (S t)
  | big_at_time_bind:
    forall b ts c r t,
    big_at_time (b, value_closure r ts c :: r) t ->
    big_at_time (bind b ts c, r) (S t)
  | big_at_time_high:
    forall r s c k t,
    item (value_suspend s c) r k ->
    big_at_time (c, s) t ->
    big_at_time (bound k, r) t.

Lemma big_has_time:
  forall c,
  big c <-> exists t, big_at_time c t.
Proof.
  split; intros.
  - induction H.
    + eexists.
      apply big_at_time_halt; auto.
    + destruct IHbig as (t, ?); eexists.
      eapply big_at_time_jump; eauto.
    + destruct IHbig as (t, ?); eexists.
      eapply big_at_time_bind; eauto.
    + destruct IHbig as (t, ?); eexists.
      eapply big_at_time_high; eauto.
  - destruct H as (t, ?).
    induction H.
    + apply big_halt; auto.
    + eapply big_jump; eauto.
    + eapply big_bind; eauto.
    + eapply big_high; eauto.
Qed.

(*
  In order to show completeness of the machine semantics, we first have to show
  some correspondence between heaps. This is a bit awkward in here as we are in
  a de Bruijn setting and because we allow for high order terms, but it may be
  simplified as such:

  We say that heap r corresponds to heap s under substitution f at t iff:
    - For every variable x, r(x[f]) corresponds to s(x) at t;

  And we say that <r; \xs.b> corresponds to <s; \ys.c> at t iff:
    - For every r', s', f', zs and m < t such that r' corresponds to s' under f'
    at m and <b, r, xs = r'(zs[f'])> @ m, we have that <c, s, ys = s'(zs)> @ m.
*)

Definition corresponding_valueF :=
  fun p (f: forall m, fst (fst m) < fst (fst p) -> Prop) =>
    let t := fst (fst p) in
    let v1 := snd (fst p) in
    let v2 := snd p in
    match v1, v2 with
    | value_closure r ts b, value_closure s us c =>
      length ts = length us /\
        forall m r' s' xs ys (H: m < t) g k,
        `{proper g} ->
        xs = map (traverse g k) ys ->
        big_at_time (b, heap_append xs r' r) m ->
        length xs = length ts ->
        (forall x: pseudoterm,
           f (m, heap_get (g k x) r', heap_get x s') H) ->
        big_at_time (c, heap_append ys s' s) m
    | value_suspend r b, value_suspend s c =>
      forall m,
      m <= t ->
      big_at_time (b, r) m ->
      big_at_time (c, s) m
    | U, U =>
      True
    | _, _ =>
      False
    end.

Definition corresponding_valueP (p: nat * value * value): Prop :=
  let wf := well_founded_ltof _ (fun p => fst (fst p)) in
  Fix wf _ corresponding_valueF p.

Definition corresponding_value t: relation value :=
  fun x y =>
    corresponding_valueP (t, x, y).

Lemma corresponding_value_isorec:
  forall t v1 v2,
  corresponding_value t v1 v2 <->
    corresponding_valueF (t, v1, v2) (fun m H => corresponding_valueP m).
Proof.
  intros.
  apply Fix_equiv with (r := fun _ => iff); intros.
  clear t v1 v2; destruct x as ((t, v1), v2).
  split; intros.
  - destruct v1; destruct v2; try contradiction.
    + assumption.
    + assumption.
    + destruct H0; split; intros.
      * assumption.
      * apply H1 with r' xs H2 g0 k; auto.
        clear H0 H1 H3 H4 H5 H6.
        intros b; apply H, H7.
  - destruct v1; destruct v2; try contradiction.
    + assumption.
    + assumption.
    + destruct H0; split; intros.
      * assumption.
      * apply H1 with r' xs H2 g0 k; auto.
        clear H0 H1 H3 H4 H5 H6.
        intros b; apply H, H7.
Qed.

Lemma corresponding_value_inv:
  forall t,
  forall P: value -> value -> Prop,
  (forall r ts b s us c,
     length ts = length us ->
     (forall m r' s' xs ys (H: m < t) g k,
        `{proper g} ->
        xs = map (traverse g k) ys ->
        big_at_time (b, heap_append xs r' r) m ->
        length xs = length ts ->
        (forall x: pseudoterm,
           corresponding_value m (heap_get (g k x) r') (heap_get x s')) ->
        big_at_time (c, heap_append ys s' s) m) ->
        P (value_closure r ts b) (value_closure s us c)) ->
  (forall r b s c,
    (forall m,
       m <= t ->
       big_at_time (b, r) m ->
       big_at_time (c, s) m) ->
    P (value_suspend r b) (value_suspend s c)) ->
  P U U ->
  forall x y,
  corresponding_value t x y -> P x y.
Proof.
  intros.
  destruct x; destruct y; try contradiction.
  - assumption.
  - apply H0; intros.
    apply H2; auto with arith.
  - rewrite corresponding_value_isorec in H2; simpl in H2.
    destruct H2.
    apply H; intros.
    + assumption.
    + apply H3 with r' xs g k; auto.
Qed.

Definition corresponding (f: nat -> pseudoterm -> pseudoterm) r s k t :=
  forall n: nat,
  corresponding_value t (heap_get (f k n) r) (heap_get n s).

Lemma heap_get_heap_append_simplification:
  forall xs n r s,
  n >= length xs ->
  heap_get n (heap_append xs r s) = heap_get (n - length xs) s.
Proof.
  induction xs; intros.
  - simpl.
    replace (n - 0) with n; try lia.
    reflexivity.
  - simpl in H.
    destruct n; try lia.
    simpl in IHxs |- *.
    rewrite IHxs; try lia.
    replace (S n - length xs) with (1 + (n - length xs)); try lia.
    simpl; reflexivity.
Qed.

Lemma heap_get_heap_context_simplification:
  forall h,
  static h ->
  forall n,
  n >= #h ->
  forall r,
  heap_get n (C2H h r) = heap_get (n - #h) r.
Proof.
  induction 1 using static_ind; simpl; intros.
  - now rewrite Nat.sub_0_r.
  - simpl in IHstatic.
    rewrite IHstatic by lia.
    replace (n - #h) with (S (n - S #h)) by lia.
    now simpl.
Qed.

(* TODO: rename me. *)

Lemma foobar:
  forall t r s xs ys,
  Forall2
    (fun x y => corresponding_valueP (t, heap_get x r, heap_get y s))
     xs ys ->
  forall p q n,
  n < length xs ->
  corresponding_value t (heap_get n (heap_append xs r p))
    (heap_get n (heap_append ys s q)).
Proof.
  intros until 1.
  dependent induction H; intros.
  - inversion H.
  - simpl in H1 |- *.
    destruct n.
    + assumption.
    + apply IHForall2.
      lia.
Qed.

Lemma corresponding_value_refl_aux:
  forall t,
  (forall m c f r s k,
     `{proper f} ->
     m <= t ->
     corresponding f r s k m ->
     big_at_time (f k c, r) m ->
     big_at_time (c, s) m) ->
  reflexive (corresponding_value t).
Proof.
  intros t ?H.
  induction t using lt_wf_ind.
  (* First, fix this inductive principle... *)
  assert (forall m, m < t -> reflexive (corresponding_value m)); intros.
  - apply H0; intros; auto.
    apply H with f r k; auto.
    lia.
  (* There we go. *)
  - clear H0.
    intro v; destruct v; simpl.
    + constructor.
    + intros m ?H ?H.
      assumption.
    + (* The main case is here. *)
      rewrite corresponding_value_isorec; simpl.
      split; intros; auto.
      simpl in H0.
      replace c with (ids 0 c) in H1; auto.
      apply H with ids (heap_append xs r' p) (length xs + 0);
        eauto with arith cps.
      intro n; unfold ids.
      destruct (le_gt_dec (length xs) n).
      * assert (length xs = length ys) by now rewrite H3, map_length.
        rewrite heap_get_heap_append_simplification by try lia.
        rewrite heap_get_heap_append_simplification by try lia.
        rewrite H7; apply H1.
        assumption.
      * apply foobar; auto.
        rewrite H3; clear H3.
        induction ys; simpl.
        --- constructor.
        --- constructor; auto.
            rewrite <- proper_respects_structure.
            apply H6.
Qed.

Lemma corresponding_lift:
  forall x r t,
  (forall m c f r s k,
     `{proper f} ->
     m <= t ->
     corresponding f r s k m ->
     big_at_time (f k c, r) m ->
     big_at_time (c, s) m) ->
  corresponding (lift 1) (x :: r) r 0 t.
Proof.
  intros; intro n.
  rewrite lift_bound_ge; try lia.
  apply corresponding_value_refl_aux; auto.
Qed.

Lemma corresponding_extension:
  forall f r s k t,
  forall P: `{proper f},
  corresponding f r s k t ->
  (forall m c f' r' s' k',
     `{proper f'} ->
     m <= t ->
     corresponding f' r' s' k' m ->
     big_at_time (f' k' c, r') m ->
     big_at_time (c, s') m) ->
  forall x y,
  corresponding_value t x y ->
  corresponding f (x :: r) (y :: s) (S k) t.
Proof.
  intros; intro n.
  destruct n.
  - rewrite proper_preserves_bound; try lia.
    simpl; assumption.
  - clear H1.
    specialize (H n).
    rewrite proper_avoids_capture.
    dependent destruction H using corresponding_value_inv.
    + destruct (f k n); try discriminate.
      simpl in x0, x |- *.
      rewrite <- x.
      sigma; simpl.
      rewrite <- x0.
      rewrite corresponding_value_isorec; simpl.
      split; eauto.
    + rename r0 into r', s0 into s'.
      destruct (f k n); try discriminate.
      * rewrite lift_bound_ge; try lia.
        simpl in x, x0 |- *.
        rewrite <- x.
        rewrite <- x0.
        intros m ?H ?H.
        simpl in H0.
        apply H; auto.
      * simpl in x, x0 |- *.
        rewrite <- x.
        sigma; simpl.
        intros m ?H ?H.
        simpl in H1.
        apply H; auto.
        dependent destruction x0.
        apply H0 with (lift 1) (x1 :: r) 0; auto with cps.
        apply corresponding_lift; intros.
        eapply H0; eauto with arith.
      * simpl in x, x0 |- *.
        rewrite <- x.
        sigma; simpl.
        intros m ?H ?H.
        simpl in H1.
        apply H; auto.
        dependent destruction x0.
        (* TODO: please refactor this bit, shall we? *)
        apply H0 with (lift 1) (x1 :: r) 0; auto with cps.
        apply corresponding_lift; intros.
        eapply H0; eauto with arith.
        sigma; auto.
    + simpl in x |- *.
      rewrite <- x.
      destruct (f k n);
        try discriminate;
        try constructor.
      sigma; simpl.
      simpl in x0 |- *.
      rewrite <- x0.
      constructor.
Qed.

Lemma corresponding_value_decrease:
  forall t v u,
  corresponding_value t v u ->
  forall m,
  m < t ->
  corresponding_value m v u.
Proof.
  intros until 1.
  dependent destruction H using corresponding_value_inv; intros.
  - rewrite corresponding_value_isorec; simpl.
    split; intros.
    + assumption.
    + eapply H0.
      * simpl in H2; lia.
      * eassumption.
      * eassumption.
      * eassumption.
      * assumption.
      * assumption.
  - intros o ?H ?H.
    simpl in H1.
    apply H; eauto with arith.
  - constructor.
Qed.

Lemma corresponding_decrease:
  forall f r s k t,
  corresponding f r s k t ->
  forall m,
  m < t ->
  corresponding f r s k m.
Proof.
  intros; intro n.
  apply corresponding_value_decrease with t; auto.
Qed.

Local Hint Resolve corresponding_decrease: cps.

Local Goal
  forall f r s k t,
  `{proper f} ->
  corresponding f r s k t ->
  (forall m c,
     m <= t ->
     big_at_time (f k c, r) m ->
     big_at_time (c, s) m) ->
  forall c,
  corresponding_value t (heap_get (f k c) r) (heap_get c s).
Proof.
  intros.
  rewrite proper_respects_structure; simpl.
  destruct c.
  - apply H0.
  - simpl.
    constructor.
  - intros m ?H ?H; simpl in H2.
    apply H1; auto.
    rewrite proper_respects_structure; simpl.
    assumption.
  - intros m ?H ?H; simpl in H2.
    apply H1; auto.
    rewrite proper_respects_structure; simpl.
    assumption.
Qed.

Local Lemma technical1:
  forall f r s k t,
  `{proper f} ->
  corresponding f r s k t ->
  (forall m c,
     m <= t ->
     big_at_time (f k c, r) m ->
     big_at_time (c, s) m) ->
  forall c,
  corresponding_value t (heap_get (f k c) r) (heap_get c s).
Proof.
  intros.
  rewrite proper_respects_structure.
  destruct c; simpl.
  - apply H0.
  - constructor.
  - intros m ?H ?H; simpl in H2.
    apply H1; auto.
    rewrite proper_respects_structure; simpl.
    assumption.
  - intros m ?H ?H; simpl in H2.
    apply H1; auto.
    rewrite proper_respects_structure; simpl.
    assumption.
Qed.

(* TODO: we most certainly can remove this lemma by now. *)

Local Lemma technical2:
  forall f t,
  `{proper f} ->
  (forall m c f' r' s' k',
     `{proper f'} ->
     m <= t ->
     corresponding f' r' s' k' m ->
     big_at_time (f' k' c, r') m ->
     big_at_time (c, s') m) ->
  forall r' s' xs ys,
  Forall2
    (fun x y => corresponding_value t (heap_get x r') (heap_get y s'))
    xs ys ->
  forall r s k,
  corresponding f r s k t ->
  corresponding f (heap_append xs r' r) (heap_append ys s' s) (length xs + k) t.
Proof.
  intros.
  dependent induction H1; simpl; intros.
  - assumption.
  - apply corresponding_extension.
    + assumption.
    + now apply IHForall2.
    + apply H0.
    + apply H1.
Qed.

Lemma corresponding_heaps_preserve_semantics:
  forall f r s k t,
  forall P: `{proper f},
  corresponding f r s k t ->
  forall c,
  big_at_time (traverse f k c, r) t ->
  big_at_time (c, s) t.
Proof.
  intros.
  generalize dependent s.
  generalize dependent r.
  generalize dependent k.
  generalize dependent f.
  generalize dependent c.
  induction t using lt_wf_ind.
  destruct c; intros.
  (* Case: bound. *)
  - simpl in H0.
    remember (f k n) as x.
    destruct x.
    + rename n0 into m.
      specialize (H1 n).
      rewrite <- Heqx in H1; simpl in H1.
      dependent destruction H0.
      rename s into r', s0 into s.
      apply nth_item with (y := U) in H0.
      rewrite H0 in H2.
      dependent destruction H2 using corresponding_value_inv.
      rename c0 into b, s0 into s'.
      apply big_at_time_high with s' b.
      * apply item_nth with U; auto.
        congruence.
      * apply H2; auto with arith.
    + inversion H0.
    + specialize (H1 n).
      rewrite <- Heqx in H1; simpl in H1.
      dependent destruction H1 using corresponding_value_inv.
      rename s0 into s'.
      apply big_at_time_high with s' c.
      * apply item_nth with U; auto.
        congruence.
      * apply H1; auto.
    + specialize (H1 n).
      rewrite <- Heqx in H1; simpl in H1.
      dependent destruction H1 using corresponding_value_inv.
      rename s0 into s'.
      apply big_at_time_high with s' c.
      * apply item_nth with U; auto.
        congruence.
      * apply H1; auto.
  (* Case: type. *)
  - inversion H0.
  (* Case: jump. *)
  - simpl in H0.
    dependent destruction H0.
    + destruct c; try discriminate.
      rename k0 into j.
      apply big_at_time_halt.
      specialize (H1 n); simpl in H1.
      simpl in x; rewrite <- x in H1.
      simpl in H1; rewrite H0 in H1.
      dependent destruction H1 using corresponding_value_inv.
      congruence.
    + destruct c; try discriminate.
      rename k0 into j, c0 into c, s into r', s0 into s.
      (* ... *)
      simpl in x.
      assert (corresponding_value (S t) (heap_get (f k n) r) (heap_get n s)) by
        auto.
      apply nth_item with (y := U) in H0.
      (*
        Since we have...

          <f(n<x>), r> @ 1+t

        By inversion, there are r', y and c such that...

          r(f(n)) = <r', \y.c>

        And...

          <c, r', y = r(f(x))> @ t

        We also know that...

          r corresponds to s through f at 1+t

        We want to show that...

          <n<x>, s> @ 1+t

        So we need to show that there are s' and b such that...

          s(n) = <s', \y.b>

        And then...

          <b, s', y = s(x)> @ t

      *)
      rewrite <- x in H4; simpl in H4.
      rewrite H0 in H4.
      dependent destruction H4 using corresponding_value_inv.
      eapply big_at_time_jump.
      * eapply item_nth; eauto.
        congruence.
      * rewrite map_length in H1.
        congruence.
      * eapply H5; eauto.
        apply technical1; eauto with cps.
        intros m d ?H ?H.
        rewrite proper_respects_structure in H7.
        apply H with f k r; eauto with arith cps.
  (* Case: bind. *)
  - simpl in H0.
    dependent destruction H0.
    apply big_at_time_bind.
    eapply H; eauto.
    apply corresponding_extension; intros.
    + assumption.
    + apply corresponding_decrease with (S t); auto.
    + apply H with f' k' r'; auto with arith.
      rewrite proper_respects_structure in H5.
      assumption.
    + rewrite corresponding_value_isorec; simpl.
      split; intros.
      * rewrite traverse_list_length.
        reflexivity.
      * simpl in H2.
        rewrite traverse_list_length in H6.
        eapply H with (f := f); eauto.
        rewrite <- H6, Nat.add_comm.
        apply technical2; eauto with cps; intros.
        --- rewrite proper_respects_structure in H11.
            eapply H; eauto with arith.
        --- rewrite H4; clear H4.
            induction ys; simpl.
            +++ constructor.
            +++ constructor; auto.
                rewrite <- proper_respects_structure.
                apply H7.
Qed.

Lemma corresponding_value_refl:
  forall t,
  reflexive (corresponding_value t).
Proof.
  intros.
  apply corresponding_value_refl_aux; intros.
  eapply corresponding_heaps_preserve_semantics.
  - eassumption.
  - eassumption.
  - rewrite proper_respects_structure in H2.
    assumption.
Qed.

(* This lemma may be a bit awkward in the de Bruijn setting, but it should be
   straightforward in the named setting. What we'd like to show in here is that
   the following rule is admissible:

             H is static      (H[c[xs/ys]] { k<ys> = c }, r) \/
           ------------------------------------------------------
                       (H[k<xs>] { k<ys> = c }, r) \/

  ...TODO...

  We now define a new heap s such that:

    s := (r, k = \ys.c, H)

  And the desired proof is as follow:

                                (c[xs/ys], s) \/
                           -------------------------
                             (c, r, ys = s(xs)) \/

  Of course, c can't refer to k neither the variables in the domain of H.

  ...TODO...

  TODO: we need to consider a substitution as used by a (CTXJMP) rule, and show
  that it is proper... we quickly sketch this, but this code should be removed
  once we start using the sigma-calculus.
*)

Local Definition RAP xs n k (c: pseudoterm) :=
  apply_parameters xs k (lift n (k + length xs) c).

Local Instance RAP_proper: forall xs n, proper (RAP xs n).
Proof.
  split; intros.
  - generalize dependent k.
    induction x using pseudoterm_deepind; intros.
    + reflexivity.
    + unfold RAP.
      rewrite lift_distributes_over_type.
      rewrite apply_parameters_distributes_over_type.
      simpl; f_equal.
      induction H; simpl; auto.
      repeat rewrite traverse_type_length.
      f_equal; auto.
      rewrite Nat.add_assoc.
      apply H.
    + unfold RAP.
      rewrite lift_distributes_over_jump.
      rewrite apply_parameters_distributes_over_jump.
      simpl; f_equal.
      * apply IHx.
      * induction H; auto.
        simpl; f_equal; auto.
        apply H.
    + unfold RAP.
      rewrite lift_distributes_over_bind.
      rewrite apply_parameters_distributes_over_bind.
      simpl; f_equal.
      * apply IHx1.
      * induction H; simpl; auto.
        repeat rewrite traverse_list_length.
        f_equal; auto.
        rewrite Nat.add_assoc.
        apply H.
      * rewrite traverse_list_length.
        replace (k + length xs + length ts) with (k + length ts + length xs)
          by lia.
        apply IHx2.
  - unfold RAP.
    rewrite lift_bound_lt by lia.
    now rewrite apply_parameters_bound_lt by lia.
  - unfold RAP, apply_parameters.
    rename n0 into m.
    destruct (le_gt_dec k m).
    + sigma; do 2 f_equal.
      (* TODO: we need smap fusion... *)
      clear l.
      induction xs; sigma; auto.
      f_equal; auto.
    + now sigma.
Qed.

Lemma apply_parameters_matches_heap_append:
  forall xs n,
  length xs > n ->
  forall s r,
  heap_get (apply_parameters xs 0 (bound n)) s =
  heap_get n (heap_append xs s r).
Proof.
  induction xs; simpl; intros.
  - inversion H.
  - rewrite apply_parameters_cons.
    destruct n.
    + rewrite apply_parameters_bound_lt by lia.
      rewrite subst_bound_eq by lia.
      now rewrite lift_zero_e_equals_e.
    + rewrite proper_avoids_capture.
      rewrite subst_lift_simplification by lia.
      rewrite lift_zero_e_equals_e.
      apply IHxs; lia.
Qed.

Lemma backwards_head_preservation:
  forall h,
  static h ->
  forall xs ts,
  length xs = length ts ->
  forall c r,
  big (bind (h (apply_parameters xs 0 (lift (S #h) (length ts) c))) ts c, r) ->
  big (bind (h (jump #h xs)) ts c, r).
Proof.
  intros.
  (* First we move our command c into the heap. *)
  dependent destruction H1.
  constructor.
  (* Then we proceed to move the enclosing context. *)
  apply <- big_static_context in H1; auto.
  apply big_static_context; auto.
  (* There's only one way to go from here. *)
  eapply big_jump with (s := r) (ts := ts) (c := c).
  - (* We simply have to skip h now! On paper this should be obvious... *)
    clear H0 H1 xs.
    edestruct context_to_heap_size as (s, ?, ?); eauto.
    rewrite H0; clear H0.
    rewrite H1; clear H1.
    clear H h.
    induction s; eauto with cps.
  - assumption.
  - (* We have a substitution that will correspond directly to the new heap. *)
    remember (C2H h (value_closure r ts c :: r)) as s.
    apply big_has_time in H1; destruct H1 as (t, ?H).
    apply big_has_time; exists t.
    (* Fix the substitution function we're using. *)
    rewrite <- H0 in H1.
    set (f := RAP xs (S #h)).
    replace (apply_parameters xs 0 _) with (f 0 c) in H1 by auto.
    (* Proceed to show the correspondence. *)
    apply corresponding_heaps_preserve_semantics with f s 0.
    + apply RAP_proper.
    + intros n.
      (* We can simplify our substitution to show the terms match: we close the
         proof by reflexivity. *)
      unfold f, RAP; simpl Nat.add.
      destruct (le_gt_dec (length xs) n).
      * rewrite heap_get_heap_append_simplification; auto.
        rewrite lift_bound_ge by lia.
        rewrite apply_parameters_bound_gt by lia.
        rewrite Heqs.
        rewrite heap_get_heap_context_simplification by (auto; lia).
        replace (S #h + n - length xs - #h) with (S (n - length xs)) by lia.
        apply corresponding_value_refl.
      * rewrite lift_bound_lt by lia.
        rewrite apply_parameters_matches_heap_append with (r := r) by auto.
        apply corresponding_value_refl.
    + rewrite <- proper_respects_structure.
      assumption.
Qed.

Lemma big_is_preserved_backwards_by_head:
  forall c1 c2,
  head c1 c2 ->
  forall r,
  big (c2, r) -> big (c1, r).
Proof.
  intros until 1.
  (* TODO: we could make an induction principle for this, as if we had a
     head_bind_left constructor... *)
  dependent destruction H.
  induction H0; simpl.
  (* Case: head_step. *)
  - apply backwards_head_preservation; auto.
  (* Case: head_bind_left. *)
  - rename h0 into s; intros.
    dependent destruction H2.
    constructor; auto.
Qed.

Lemma convergent_term_is_trivially_final:
  forall c n,
  converges c n ->
  forall r,
  length r <= n -> big (c, r).
Proof.
  induction 1; intros.
  (* Case: halt. *)
  - constructor.
    generalize dependent k.
    induction r; intros.
    + destruct k; auto.
    + simpl in H.
      destruct k; try lia.
      simpl; apply IHr.
      lia.
  (* Case: bind. *)
  - constructor.
    apply IHconverges.
    simpl; lia.
Qed.

Lemma head_evaluation_implies_big:
  forall c n,
  eval c n ->
  big (c, []).
Proof.
  intros c1 n (c2, ?, ?).
  apply clos_rt_rt1n_iff in H.
  induction H.
  (* Case: refl. *)
  - apply convergent_term_is_trivially_final with n.
    + assumption.
    + simpl; lia.
  (* Case: step. *)
  - apply big_is_preserved_backwards_by_head with y.
    + assumption.
    + firstorder.
Qed.

(* -------------------------------------------------------------------------- *)

(* TODO: we also define sumup in [Normalization.v]... move to a common place! *)

Definition sumup {T} (f: T -> nat) (ts: list T): nat :=
  fold_right Nat.add 0 (map f ts).

Definition heap_depth (r: heap): nat :=
  let fix value_depth (v: value): nat :=
    match v with
    | value_closure r _ _ =>
      1 + sumup value_depth r
    | value_suspend r _ =>
      1 + sumup value_depth r
    | value_undefined =>
      1
    end
  in sumup value_depth r.

Lemma smaller_heap_tail:
  forall {r r' v},
  r = v :: r' ->
  heap_depth r' < heap_depth r.
Proof.
  intros; subst.
  destruct v; unfold heap_depth, sumup; simpl; lia.
Qed.

Lemma smaller_heap_closure_heap:
  forall {r r' s ts c},
  r = value_closure s ts c :: r' ->
  heap_depth s < heap_depth r.
Proof.
  intros; subst; unfold heap_depth, sumup; simpl; lia.
Qed.

Lemma heap_depth_is_well_founded:
  well_founded (ltof _ heap_depth).
Proof.
  apply well_founded_ltof.
Defined.

(* Our idea is to define a context by induction on the heap in that we can check
   that 1) the context is static, 2) the context binds the same variables as the
   heap defines, and 3) we have that jumps are preserved by bisimilarity.

   In particular, we need to define:

     [r, k = <s; \xs.c>] = [r][[-] { k<xs> = [s][c] }]

   As the heap isn't dependent (r doesn't bind in s or c), we assume, without
   loss of generality that the free variables in s and c are different from the
   ones bound by r. Note also that, in the de Bruijn setting, we have to switch
   the indexes bound in xs and s.
*)

Definition heap_to_context :=
  Fix heap_depth_is_well_founded (fun _ => context) (fun r f =>
    match r as x return (r = x -> context) with
    | value_closure t ts c :: s =>
      fun H =>
        let h := f _ (smaller_heap_tail H) in
        let i := f _ (smaller_heap_closure_heap H) in
        compose_context h (context_left context_hole ts
          (* TODO: add renaming constraints. *)
          (i c))
    | value_suspend t c :: s =>
      fun H =>
        context_hole
    | value_undefined :: s =>
      fun H =>
        context_hole
    | [] =>
      fun H =>
        context_hole
    end eq_refl).

Coercion heap_to_context: heap >-> context.

Lemma heap_to_context_nil:
  heap_to_context [] = context_hole.
Proof.
  reflexivity.
Qed.

Lemma heap_to_context_closure_unfold:
  forall r s ts c,
  heap_to_context (value_closure s ts c :: r) =
    compose_context (heap_to_context r)
      (context_left context_hole ts (heap_to_context s c)).
Proof.
  intros.
  unfold heap_to_context.
  rewrite Fix_eq; simpl.
  - fold heap_to_context.
    reflexivity.
  - intros.
    destruct x; simpl; auto.
    destruct v; simpl; auto.
    now do 2 rewrite H.
Qed.

Lemma heap_to_context_undefined_unfold:
  forall r,
  heap_to_context (value_undefined :: r) = context_hole.
Proof.
  intros.
  unfold heap_to_context.
  rewrite Fix_eq; simpl.
  - reflexivity.
  - intros.
    destruct x; simpl; auto.
    destruct v; simpl; auto.
    now do 2 rewrite H.
Qed.

Lemma heap_to_context_suspend_unfold:
  forall r s c,
  heap_to_context (value_suspend s c :: r) = context_hole.
Proof.
  intros.
  unfold heap_to_context.
  rewrite Fix_eq; simpl.
  - reflexivity.
  - intros.
    destruct x; simpl; auto.
    destruct v; simpl; auto.
    now do 2 rewrite H.
Qed.

Lemma compose_context_hole_right:
  forall h,
  compose_context h context_hole = h.
Proof.
  induction h; simpl; congruence.
Qed.

Lemma heap_to_context_app:
  forall r s,
  heap_to_context (r ++ s) =
    compose_context (heap_to_context s) (heap_to_context r).
Proof.
  induction r; simpl; intros.
  - (* Of course. *)
    admit.
  - destruct a.
    + admit.
    + admit.
    + do 2 rewrite heap_to_context_closure_unfold.
      rewrite IHr; simpl.
      admit.
Admitted.

Lemma static_heap_to_context:
  forall r,
  static (heap_to_context r).
Proof.
  induction r.
  - constructor.
  - destruct a.
    + rewrite heap_to_context_undefined_unfold.
      constructor.
    + rewrite heap_to_context_suspend_unfold.
      constructor.
    + rewrite heap_to_context_closure_unfold.
      apply static_compose_context; auto with cps.
Qed.

(* -------------------------------------------------------------------------- *)

(* NOTE (counterexample): the definition of [heap_to_context] above is still
   missing the renaming constraints mentioned in its own TODO comment. Namely,
   for a closure <s; \ts: c>, the body c is translated as [s][c], which is then
   placed *under* the parameters ts; so, inside of c, the innermost variables
   are the ones bound by s, followed by the ones bound by ts. In the machine,
   however, c is run in the heap (heap_append xs r s), i.e., the innermost
   variables are the arguments (matching ts) and only then comes s. As these
   two orders are reversed, the translation is unsound as it stands, and the
   three lemmas [heap_to_context_app], [heap_to_context_preserves_jumps] and
   [heap_to_context_preserves_semantics] below are all FALSE as stated.

   The following definitions give an explicit counterexample for the last two
   of those. We take the heap r = [<[<[]; \void: 0<0>]; \void: 0<0>>], and the
   command 0<1>; the machine halts on it (the argument, 1, is undefined in r,
   so, in the machine, the body 0<0> of the closure jumps to an undefined
   variable), but the translated term is (0<1> { void = omega }), which head
   reduces to (omega { void = omega }), and thus diverges. *)

Definition counterexample_inner_closure: value :=
  value_closure [] [void] (jump 0 [bound 0]).

Definition counterexample_closure: value :=
  value_closure [counterexample_inner_closure] [void] (jump 0 [bound 0]).

Definition counterexample_heap: heap :=
  [counterexample_closure].

Definition counterexample_command: pseudoterm :=
  jump 0 [bound 1].

Lemma counterexample_big:
  big (counterexample_command, counterexample_heap).
Proof.
  apply big_jump with (s := [counterexample_inner_closure]) (ts := [void])
    (c := jump 0 [bound 0]).
  - constructor.
  - reflexivity.
  - simpl.
    apply big_halt.
    reflexivity.
Qed.

Lemma counterexample_term:
  heap_to_context counterexample_heap counterexample_command =
    bind (jump 0 [bound 1]) [void] omega.
Proof.
  unfold counterexample_heap, counterexample_closure.
  unfold counterexample_inner_closure, counterexample_command.
  do 2 rewrite heap_to_context_closure_unfold.
  repeat rewrite heap_to_context_nil.
  reflexivity.
Qed.

Lemma counterexample_head:
  head (bind (jump 0 [bound 1]) [void] omega) (bind omega [void] omega).
Proof.
  assert (LONGJMP head) as H by apply head_longjmp.
  unfold LONGJMP in H.
  specialize H with (h := context_hole) (r := context_hole)
    (xs := [bound 1]) (ts := [void]) (c := omega).
  simpl in H.
  apply H; auto with cps.
Qed.

Lemma counterexample_diverges:
  diverges (heap_to_context counterexample_heap counterexample_command).
Proof.
  rewrite counterexample_term.
  apply diverges_head with (bind omega [void] omega).
  - apply diverges_static_context
      with (h := context_left context_hole [void] omega).
    + auto with cps.
    + apply omega_diverges.
  - apply counterexample_head.
Qed.

Lemma heap_to_context_app_is_false:
  ~ (forall r s: heap,
     heap_to_context (r ++ s) =
       compose_context (heap_to_context s) (heap_to_context r)).
Proof.
  intros H.
  specialize (H [value_undefined] [value_closure [] [] void]).
  simpl in H.
  do 2 rewrite heap_to_context_undefined_unfold in H.
  discriminate.
Qed.

Lemma heap_to_context_preserves_jumps_is_false:
  ~ (forall (r s: heap) ts c k xs,
     length ts = length xs ->
     item (value_closure s ts c) r k ->
     [r (jump k xs) ~~ heap_append xs r s c]).
Proof.
  intros H.
  specialize (H counterexample_heap [counterexample_inner_closure] [void]
    (jump 0 [bound 0]) 0 [bound 1] eq_refl).
  replace (heap_append [bound 1] counterexample_heap
    [counterexample_inner_closure]) with
      (value_undefined :: [counterexample_inner_closure]) in H by reflexivity.
  rewrite heap_to_context_undefined_unfold in H.
  specialize (H (item_car _ _)).
  destruct barb_weak_convergence with
    (b := heap_to_context counterexample_heap (jump 0 [bound 1]))
    (c := context_hole (jump 0 [bound 0])) (k := 0) as (?, ?); auto.
  apply counterexample_diverges.
  exists 0.
  unfold counterexample_command.
  apply H1.
  exists (jump 0 [bound 0]); simpl; auto with cps.
Qed.

Lemma heap_to_context_preserves_semantics_is_false:
  ~ (forall c r,
     big (c, r) ->
     exists n,
     eval (r c) n).
Proof.
  intros H.
  destruct H with counterexample_command counterexample_heap as (n, ?).
  - apply counterexample_big.
  - apply counterexample_diverges.
    exists n.
    destruct H0 as (d, ?, ?).
    exists d; auto.
    now apply star_rt_head.
Qed.

Lemma heap_to_context_preserves_jumps:
  forall (r s: heap) ts c k xs,
  length ts = length xs ->
  item (value_closure s ts c) r k ->
  [r (jump k xs) ~~ heap_append xs r s c].
Proof.
  intros.
  apply barb_sema.
  admit.
Admitted.

(* Soundness! *)

Lemma heap_to_context_preserves_semantics:
  forall c r,
  big (c, r) ->
  exists n,
  eval (r c) n.
Proof.
  intros.
  remember (c, r) as p.
  generalize dependent r.
  generalize dependent c.
  induction H; intros.
  (* Case: halt. *)
  - dependent destruction Heqp.
    rename r0 into r.
    admit.
  (* Case: jump. *)
  - dependent destruction Heqp.
    rename r0 into r.
    specialize (IHbig _ _ eq_refl) as (n, ?).
    exists n.
    apply weak_convergence_characterization in H2.
    apply weak_convergence_characterization.
    apply barb_weak_convergence with (heap_append xs r s c).
    + now apply heap_to_context_preserves_jumps with ts.
    + assumption.
  (* Case: bind. *)
  - dependent destruction Heqp.
    rename r0 into r.
    specialize (IHbig _ _ eq_refl) as (n, ?).
    exists n.
    rewrite heap_to_context_closure_unfold in H0.
    rewrite compose_context_is_sound in H0; simpl in H0.
    admit.
  (* Case: high. *)
  - dependent destruction Heqp.
    rename r0 into r.
    specialize (IHbig _ _ eq_refl) as (n, ?).
    admit.
Admitted.

Lemma big_implies_head_evaluation:
  forall c,
  big (c, []) ->
  exists n,
  eval c n.
Proof.
  intros.
  apply heap_to_context_preserves_semantics in H as (n, ?).
  rewrite heap_to_context_nil in H.
  now exists n.
Qed.

(* -------------------------------------------------------------------------- *)

Theorem machine_correctness:
  forall c,
  big (c, []) <-> (exists n, eval c n).
Proof.
  split; intros.
  - now apply big_implies_head_evaluation.
  - destruct H as (n, ?).
    now apply head_evaluation_implies_big with n.
Qed.

Definition machine_equiv: relation pseudoterm :=
  fun b c =>
    forall h: context,
    big (h b, []) <-> big (h c, []).

Lemma machine_equiv_refl:
  reflexive machine_equiv.
Proof.
  firstorder.
Qed.

Lemma machine_equiv_sym:
  symmetric machine_equiv.
Proof.
  firstorder.
Qed.

Lemma machine_equiv_trans:
  transitive machine_equiv.
Proof.
  firstorder.
Qed.

Lemma machine_equiv_bind_left:
  LEFT machine_equiv.
Proof.
  intros b1 b2 ts c ? h.
  specialize (H (compose_context h (context_left context_hole ts c))).
  do 2 rewrite compose_context_is_sound in H.
  now simpl in H.
Qed.

Lemma machine_equiv_bind_right:
  RIGHT machine_equiv.
Proof.
  intros b ts c1 c2 ? h.
  specialize (H (compose_context h (context_right b ts context_hole))).
  do 2 rewrite compose_context_is_sound in H.
  now simpl in H.
Qed.

(* -------------------------------------------------------------------------- *)

(* A stack of n bindings, all of them binding the same parameters and sharing
   the same body. This is used below in order to build a context which is able
   to tell apart two terms that halt at two different continuations. *)

Fixpoint machine_stack (n: nat) (ts: list pseudoterm) (c: pseudoterm): context :=
  match n with
  | 0 =>
    context_hole
  | S m =>
    context_left (machine_stack m ts c) ts c
  end.

Lemma machine_stack_is_static:
  forall n ts c,
  static (machine_stack n ts c).
Proof.
  induction n; simpl; intros.
  - constructor.
  - constructor; auto.
Qed.

Global Hint Resolve machine_stack_is_static: cps.

Lemma machine_stack_bvars:
  forall n ts c,
  #(machine_stack n ts c) = n.
Proof.
  induction n; simpl; intros; auto.
Qed.

Lemma machine_stack_compose:
  forall a b ts c,
  compose_context (machine_stack a ts c) (machine_stack b ts c) =
    machine_stack (a + b) ts c.
Proof.
  induction a; simpl; intros; auto.
  now rewrite IHa.
Qed.

Lemma machine_stack_split:
  forall k j,
  k < j ->
  forall ts c e,
  machine_stack j ts c e =
    machine_stack (j - S k) ts c (bind (machine_stack k ts c e) ts c).
Proof.
  intros.
  replace j with (j - S k + S k) at 1 by lia.
  rewrite <- machine_stack_compose.
  rewrite compose_context_is_sound.
  reflexivity.
Qed.

(* NOTE: this is a copy of [converges_static_jump], which is not available in
   the current compiled version of [Local.Observational]. *)

Lemma converges_in_static_context:
  forall h,
  static h ->
  forall n xs,
  converges (h (jump (n + #h) xs)) n.
Proof.
  induction 1; simpl; intros.
  - rewrite Nat.add_0_r; constructor.
  - constructor.
    replace (n + S #h) with (S n + #h) by lia.
    apply IHstatic.
Qed.

Lemma converges_static_context_intro:
  forall h,
  static h ->
  forall e n,
  converges e (n + #h) ->
  converges (h e) n.
Proof.
  induction 1; simpl; intros.
  - now rewrite Nat.add_0_r in H.
  - constructor.
    apply IHstatic.
    replace (S n + #h) with (n + S #h) by lia.
    assumption.
Qed.

Lemma converges_decomposition:
  forall e n,
  converges e n ->
  exists2 h,
  static h & exists xs, e = h (jump (n + #h) xs).
Proof.
  intros.
  apply converges_inv with (P := fun e n =>
    exists2 h, static h & exists xs, e = h (jump (n + #h) xs)).
  - clear e n H; intros h xs n ?.
    exists h; auto.
    now exists xs.
  - assumption.
Qed.

(* Given two terms which halt at two different continuations, we may build a
   context which will make the first one halt while the second one diverges:
   we simply bind the continuation of the second one to the looping term. *)

Lemma machine_discriminating_context:
  forall x k y j,
  k < j ->
  eval x k ->
  eval y j ->
  exists g: context,
  cps_terminates (g x) /\ diverges (g y).
Proof.
  intros x k y j ? (x', ?, ?) (y', ?, ?).
  apply converges_decomposition in H1 as (hx, ?, (xs, ?)).
  apply converges_decomposition in H3 as (hy, ?, (ys, ?)).
  exists (context_left (machine_stack j xs
    (jump (bound (j + length xs)) [])) ys omega).
  split; simpl.
  (* The first term halts. *)
  - exists k.
    apply weak_convergence_characterization.
    eexists.
    + eapply rt_trans.
      * apply rt_head_bind_left.
        apply rt_head_static_context; eauto with cps.
      * subst x'.
        rewrite machine_stack_split with (k := k) by lia.
        rewrite <- compose_context_is_sound.
        apply rt_step.
        apply head_bind_left.
        replace (k + #hx) with
          (#(compose_context (machine_stack k xs
            (jump (bound (j + length xs)) [])) hx)).
        { apply head_longjmp; auto with cps.
          apply static_compose_context; auto with cps. }
        { rewrite compose_context_bvars.
          rewrite machine_stack_bvars; lia. }
    + rewrite lift_distributes_over_jump.
      rewrite lift_bound_ge by lia.
      rewrite apply_parameters_distributes_over_jump.
      rewrite apply_parameters_bound_gt by lia.
      rewrite compose_context_bvars.
      rewrite machine_stack_bvars.
      simpl map.
      constructor.
      apply converges_static_context_intro; auto with cps.
      rewrite machine_stack_bvars.
      constructor.
      apply converges_static_context_intro.
      * apply static_compose_context; auto with cps.
      * rewrite compose_context_bvars.
        rewrite machine_stack_bvars.
        replace (S (S k + (j - S k)) + (k + #hx)) with
          (S (k + #hx) + (j + length xs) - length xs) by lia.
        constructor.
  (* The second term diverges. *)
  - apply diverges_from_jump with
      (h := compose_context (machine_stack j xs
        (jump (bound (j + length xs)) [])) hy) (xs := ys).
    + apply omega_diverges.
    + apply static_compose_context; auto with cps.
    + rewrite compose_context_bvars.
      rewrite machine_stack_bvars.
      rewrite compose_context_is_sound.
      subst y'.
      apply rt_head_static_context; auto with cps.
    + reflexivity.
Qed.

Lemma machine_equiv_distinct_barbs:
  forall b c,
  machine_equiv b c ->
  forall (h: context) k j,
  k < j ->
  eval (h b) k ->
  eval (h c) j ->
  False.
Proof.
  intros b c He h k j Hlt Hb Hc.
  destruct machine_discriminating_context with (h b) k (h c) j
    as (g, (Ht, Hd)); auto.
  specialize (He (compose_context g h)).
  do 2 rewrite compose_context_is_sound in He.
  apply Hd.
  destruct Ht as (n, Ht).
  apply weak_convergence_characterization in Ht.
  assert (big (g (h b), [])) as Hgb.
  - apply machine_correctness.
    now exists n.
  - apply He in Hgb.
    apply machine_correctness in Hgb as (m, Hgc).
    exists m.
    now apply weak_convergence_characterization.
Qed.

Lemma machine_semantics_preserves_barb:
  forall b c,
  machine_equiv b c ->
  forall (h: context) k,
  eval (h b) k ->
  eval (h c) k.
Proof.
  intros.
  (* Since h b halts, and b is machine equivalent to c, we know that c also has
     to halt to some continuation. *)
  assert (exists k, eval (h b) k) by eauto.
  apply machine_correctness in H1.
  apply H in H1.
  apply machine_correctness in H1 as (j, ?).
  (* Now, we have to show that k has to be the same as j. *)
  destruct (Nat.eq_dec k j); subst.
  - (* If they are the same, we are done. *)
    assumption.
  - (* If they aren't, we have a contradiction given that b and c should always
       halt if and only if the other does for every possible context. *)
    exfalso.
    (* We have that h b will reduce to some b' such that it halts at a variable
       k, and h c will reduce to some c' such that it halts at a variable j. *)
    destruct H0 as (b', ?, ?).
    destruct H1 as (c', ?, ?).
    (* However, since k and j are not the same, b' and c' have, respectively,
       k<xs> and j<ys> at their head positions. We can thus build a context r
       such that r = [] { k<...> = f<> } { j<...> = O }, by using the right
       arities for parameters and taking f to be fresh and O to be the looping
       continuation (omega). We then can check that (r . h) b will still halt,
       thus we know that (r . h) c should halt as well, but it will loop. *)
    assert (eval (h b) k) as Hb by (exists b'; assumption).
    assert (eval (h c) j) as Hc by (exists c'; assumption).
    destruct (lt_eq_lt_dec k j) as [ [ ? | ? ] | ? ]; try lia.
    + apply machine_equiv_distinct_barbs with b c h k j; auto.
    + apply machine_equiv_distinct_barbs with c b h j k; auto.
      now apply machine_equiv_sym.
Qed.

Lemma machine_equiv_preserves_observational_equivalence:
  forall b c,
  machine_equiv b c ->
  forall h: context,
  observational_equivalence head converges (h b) (h c).
Proof.
  intros b c ? h k; split; intros.
  - now apply machine_semantics_preserves_barb with b.
  - now apply machine_semantics_preserves_barb with c.
Qed.

Lemma barb_context:
  forall h: context,
  forall b c,
  [b ~~ c] -> [h b ~~ h c].
Proof.
  induction h; simpl; intros.
  - assumption.
  - apply barb_bind_left; auto.
  - apply barb_bind_right; auto.
Qed.

Lemma rt_head_is_linear:
  forall x y,
  rt(head) x y ->
  forall z,
  rt(head) x z ->
  rt(head) y z \/ rt(head) z y.
Proof.
  intros x y ?.
  apply clos_rt_rt1n_iff in H.
  induction H; intros w ?.
  - left; assumption.
  - apply clos_rt_rt1n_iff in H1.
    dependent destruction H1.
    + right.
      apply clos_rt_rt1n_iff.
      econstructor 2; eauto.
    + assert (y = y0) by (eapply head_is_a_function; eauto).
      subst.
      apply IHclos_refl_trans_1n.
      now apply clos_rt_rt1n_iff.
Qed.

Lemma head_is_confluent:
  confluent head.
Proof.
  intros x y ? z ?.
  destruct rt_head_is_linear with x y z as [ ? | ? ]; auto.
  - exists z; auto with cps.
  - exists y; auto with cps.
Qed.

Lemma rt_head_from_normal_form:
  forall b c,
  rt(head) b c ->
  normal head b ->
  b = c.
Proof.
  intros.
  apply clos_rt_rt1n_iff in H.
  destruct H.
  - reflexivity.
  - exfalso.
    now apply H0 with y.
Qed.

Theorem machine_equiv_characterization:
  same_relation machine_equiv barb.
Proof.
  split; intros b c ?.
  - intros h.
    exists (observational_equivalence head converges).
    + apply observational_equivalence_is_a_barbed_bisimulation.
      * (* Clearly, as head is deterministic! *)
        apply head_is_confluent.
      * clear H h b c.
        intros b c ? k ?.
        (* Well, if b converges, then b = c and we're done. *)
        assert (b = c) as He.
        { apply rt_head_from_normal_form; auto.
          now apply convergence_implies_head_normal_form with k. }
        subst.
        exists c; auto with cps.
    + now apply machine_equiv_preserves_observational_equivalence.
  - intros h; split; intros.
    + apply machine_correctness in H0 as (k, ?).
      apply weak_convergence_characterization in H0.
      apply machine_correctness; exists k.
      apply weak_convergence_characterization.
      apply barb_weak_convergence with (h b).
      * (* Huh, clearly, as barbed congruence is, well, a congruence. *)
        apply barb_sym.
        now apply barb_context.
      * assumption.
    + apply machine_correctness in H0 as (k, ?).
      apply weak_convergence_characterization in H0.
      apply machine_correctness; exists k.
      apply weak_convergence_characterization.
      apply barb_weak_convergence with (h c).
      * (* Just as above. *)
        now apply barb_context.
      * assumption.
Qed.
