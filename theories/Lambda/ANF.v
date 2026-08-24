(******************************************************************************)
(*   Copyright (c) 2019--2023 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import Arith.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Substitution.
Require Export Local.Lambda.Calculus.
Require Export Local.Lambda.PlotkinCBV.

(* The following comes from Sabry and Felleisen's "Reasoning About Programs in
   Continuation-Passing Style"... this is the set of A-reductions, which extends
   Plotkin's CBV calculus. We can compare the reduction rules from here to the
   companion paper, "The Essence of Compiling with Continuations". We expect a
   few things from here: (1) the simulation should extend to A, I hope, (2) that
   there should be a Galois connection between the CPS-calculus and the ANF
   calculus, so that we can reuse our operational semantics in there.

   Additionaly, we could prove the results from the above paper, as a treat. *)

Inductive evaluation: context -> Prop :=
  | evaluation_hole:
    evaluation context_hole
  | evaluation_application_left:
    forall f x,
    evaluation f ->
    evaluation (context_application_left f x)
  | evaluation_application_right:
    forall v x,
    evaluation x ->
    value v ->
    evaluation (context_application_right v x).

Local Goal
  forall e1 e2,
  cbv e1 e2 ->
  forall h,
  evaluation h ->
  cbv (h e1) (h e2).
Proof.
  induction 2; simpl.
  - assumption.
  - constructor.
    assumption.
  - constructor.
    + assumption.
    + assumption.
Qed.

Local Notation ABS := abstraction.
Local Notation APP := application.

(* Beware of de Bruijn math below. I wish there was a better way to do this. *)

Inductive anf: relation term :=
  (* Eta-v: \x.V x -> V, given x not free in V. *)
  | anf_etav:
    forall t V,
    value V ->
    not_free 0 V ->
    anf (ABS t (APP V 0)) V
  (* Beta-lift: E[(\x.M) N] -> (\x.E[M]) N, if x not free in E. This can be
     split in two cases, since allowing E to be just a hole would lead to a
     reflexive relation. *)
  | anf_beta_lift_left:
    (* Sigma-1: (\x.M) N L -> (\x.M L) N *)
    forall t M N L,
    anf (APP (APP (ABS t M) N) L)
        (APP (ABS t (APP M (lift 1 0 L))) N)
  | anf_beta_lift_right:
    (* Sigma-3: V ((\x.M) N) -> (\x.V M) N *)
    forall V t M N,
    value V ->
    anf (APP V (APP (ABS t M) N))
        (APP (ABS t (APP (lift 1 0 V) M)) N)
  (* Beta-flat: E[M N L] -> (\x.E[x L]) (M N), if x not free in E, L. We are
     free to ignore E in here, because performing a beta-flat in here will then
     make a beta-lift redex, resulting in the expected term. *)
  | anf_beta_flat:
    forall t M N L,
    anf (APP (APP M N) L)
        (APP (ABS t (APP 0 (lift 1 0 L))) (APP M N))
  (* Beta-id: (\x.x) M -> M. *)
  | anf_beta_id:
    forall t M,
    anf (APP (ABS t 0) M) M
  (* Beta-omega: (\x.E[y x]) M -> E[y M], if x not free in E[y]. Is there a way
     to factor this so that we don't need the E...? *)
  | anf_beta_omega:
    forall t E x y M,
    evaluation E ->
    x = context_bvars E ->
    y <> context_bvars E ->
    anf (APP (ABS t (context_lift 1 0 E (APP (lift 1 x (bound y)) x))) M)
        (E (APP y (lift x 0 M))).

(* Count the number of applications on the left-hand side of an application. *)

Fixpoint unnamed_subterms e: nat :=
  match e with
  | bound _ =>
    0
  | abstraction _ b =>
    unnamed_subterms b
  | application (application _ _ as f) x =>
    1 + unnamed_subterms f + unnamed_subterms x
  | application f x =>
    unnamed_subterms f + unnamed_subterms x
  end.

Lemma unnamed_subterms_lift:
  forall e i k,
  unnamed_subterms (lift i k e) = unnamed_subterms e.
Proof.
  sigma.
  induction e; sigma; simpl; intros.
  - destruct (le_gt_dec k n); sigma; auto.
  - apply IHe.
  - rewrite IHe1, IHe2.
    destruct e1; simpl; auto.
    destruct (le_gt_dec k n); sigma; auto.
Qed.

Lemma unnamed_subterms_context_lift:
  forall h i k e,
  unnamed_subterms (context_lift i k h e) = unnamed_subterms (h e).
Proof.
  induction h; simpl; intros.
  - reflexivity.
  - apply IHh.
  - rewrite unnamed_subterms_lift.
    rewrite IHh; destruct h; simpl; auto.
  - rewrite unnamed_subterms_lift.
    rewrite IHh; destruct f; simpl; auto.
    destruct (le_gt_dec k n); sigma; auto.
Qed.

Notation cmp a b := (a = b \/ a > b).

Local Goal
  forall a b,
  anf a b ->
  cmp (unnamed_subterms a) (unnamed_subterms b).
Proof.
  induction 1; intros.
  (* Case: eta-v. *)
  - left.
    destruct H; simpl; lia.
  (* Case: sigma-1. *)
  - destruct M; simpl.
    + right.
      rewrite unnamed_subterms_lift.
      lia.
    + right.
      rewrite unnamed_subterms_lift.
      lia.
    + (* Here it decreases! *)
      left.
      rewrite unnamed_subterms_lift.
      lia.
  (* Case: sigma-3. *)
  - left.
    destruct H; simpl.
    + auto.
    + rewrite unnamed_subterms_lift.
      sigma; simpl.
      lia.
  (* Case: beta-flat. *)
  - (* Here it decreases! *)
    right; simpl.
    rewrite unnamed_subterms_lift.
    lia.
  (* Case: beta-id. *)
  - left; simpl; auto.
  (* Case: beta-omega. *)
  - (* Aw crap... *)
    left; simpl.
    rewrite unnamed_subterms_context_lift.
    (* We don't actually care about beta in here... *)
    clear H0 H1.
    induction H; simpl.
    + rewrite unnamed_subterms_lift.
      destruct (le_gt_dec x y); simpl.
      * sigma; simpl.
        (* TODO: is there any way to simplify this step? *)
        replace (@inst term term _ _ _ (subst_lift x)) with
          (@lift term term _ _ x 0) by auto.
        now rewrite unnamed_subterms_lift.
      * sigma; simpl.
        (* TODO: is there any way to simplify this step? *)
        replace (@inst term term _ _ _ (subst_lift x)) with
          (@lift term term _ _ x 0) by auto.
        now rewrite unnamed_subterms_lift.
    + rewrite <- IHevaluation.
      (* I was not expecting this to work, but... hey! It did! *)
      destruct f; simpl; lia.
    + rewrite <- IHevaluation.
      destruct H0; simpl; lia.
Qed.

(* Count the number of beta redexes within applications. *)

Definition is_beta e :=
  match e with
  | application (abstraction _ _) _ =>
    1
  | _ =>
    0
  end.

Lemma is_beta_lift:
  forall e i k,
  is_beta (lift i k e) = is_beta e.
Proof.
  destruct e; simpl; intros.
  - destruct (le_gt_dec k n); sigma; auto.
  - reflexivity.
  - destruct e1; simpl; auto.
    destruct (le_gt_dec k n); sigma; auto.
Qed.

Fixpoint inner_computations e: nat :=
  match e with
  | bound _ =>
    0
  | abstraction _ b =>
    inner_computations b
  | application f x =>
    is_beta f + is_beta x + inner_computations f + inner_computations x
  end.

(*
  Rules 1, 5 and 6 decrease the term size, while not changing the number of
  inner lets nor the number of unnamed stuff.

  Rules 2 and 3 decrease the number of inner lets, while not changing the number
  of unnamed stuff.

  Rule 4 decreases the number of unnamed stuff.
*)

Local Goal
  forall e1 e2,
  anf e1 e2 ->
  rst(full) e1 e2.
Proof.
  induction 1.
  - (* Ok, eta of course doesn't hold. *)
    admit.
  - eapply rst_trans.
    apply rst_step.
    apply full_application_left.
    apply full_beta.
    apply rst_sym.
    eapply rst_trans.
    apply rst_step.
    apply full_beta.
    simpl; sigma.
    eauto with cps.
  - eapply rst_trans.
    apply rst_step.
    apply full_application_right.
    apply full_beta.
    apply rst_sym.
    eapply rst_trans.
    apply rst_step.
    apply full_beta.
    simpl; sigma.
    eauto with cps.
  - apply rst_sym.
    eapply rst_trans.
    apply rst_step.
    apply full_beta.
    simpl; sigma.
    eauto with cps.
  - eapply rst_trans.
    apply rst_step.
    apply full_beta.
    simpl; sigma.
    eauto with cps.
  - eapply rst_trans.
    apply rst_step.
    apply full_beta.
    simpl.
    rewrite context_subst_is_sound.
    simpl.
    rewrite Nat.add_0_r.
    rewrite context_lift_bvars.
    rewrite <- H0.
    sigma.
    (* Of course! *)
    admit.
Admitted.

(* -------------------------------------------------------------------------- *)
(* The goal above is FALSE as stated: the eta-v rule is not sound for the full
   beta reduction relation, which, as noted in [Local.Lambda.Calculus], does not
   include eta on purpose. In order to check that, we develop the (standard)
   Church-Rosser property for full beta reduction, by using the Tait and
   Martin-Lof method of parallel reductions, and then we note that both terms
   related by an instance of the eta-v rule may be distinct normal forms. *)

(* We start with a few de Bruijn bookkeeping equations. Notice that we avoid the
   [sigma] tactic whenever it would rely on one of the substitution lemmas which
   are still admitted over in [Local.Substitution]: we would rather have all of
   the development below be free of any additional axioms. *)

Lemma cr_lift_bound_lt:
  forall i k n,
  k > n ->
  lift i k (bound n) = bound n.
Proof.
  Transparent Substitution.lift.
  intros.
  unfold Substitution.lift, Substitution.traverse; simpl.
  unfold lift_fun.
  destruct (le_gt_dec k n).
  - lia.
  - reflexivity.
  Opaque Substitution.lift.
Qed.

Lemma cr_lift_bound_ge:
  forall i k n,
  k <= n ->
  lift i k (bound n) = bound (i + n).
Proof.
  Transparent Substitution.lift.
  intros.
  unfold Substitution.lift, Substitution.traverse; simpl.
  unfold lift_fun.
  destruct (le_gt_dec k n).
  - reflexivity.
  - lia.
  Opaque Substitution.lift.
Qed.

Lemma cr_lift_abstraction:
  forall i k t b,
  lift i k (abstraction t b) = abstraction t (lift i (S k) b).
Proof.
  intros; now sigma.
Qed.

Lemma cr_lift_application:
  forall i k f x,
  lift i k (application f x) = application (lift i k f) (lift i k x).
Proof.
  intros; now sigma.
Qed.

Lemma cr_subst_abstraction:
  forall y k t b,
  subst y k (abstraction t b) = abstraction t (subst y (S k) b).
Proof.
  intros; now sigma.
Qed.

Lemma cr_subst_application:
  forall y k f x,
  subst y k (application f x) = application (subst y k f) (subst y k x).
Proof.
  intros; now sigma.
Qed.

Lemma cr_subst_bound_lt:
  forall x k n,
  k > n ->
  subst x k (bound n) = bound n.
Proof.
  Transparent Substitution.subst.
  Transparent Substitution.inst_rec.
  intros.
  unfold Substitution.subst, Substitution.inst_rec, Substitution.traverse;
    simpl.
  destruct (le_gt_dec k n).
  - lia.
  - reflexivity.
  Opaque Substitution.subst.
  Opaque Substitution.inst_rec.
Qed.

Lemma cr_subst_bound_eq:
  forall x k,
  subst x k (bound k) = lift k 0 x.
Proof.
  Transparent Substitution.subst.
  Transparent Substitution.inst_rec.
  Transparent Substitution.lift.
  intros.
  unfold Substitution.subst, Substitution.inst_rec, Substitution.lift,
    Substitution.traverse; simpl.
  destruct (le_gt_dec k k) as [ ? | ? ]; try lia.
  replace (k - k) with 0 by lia.
  reflexivity.
  Opaque Substitution.subst.
  Opaque Substitution.inst_rec.
  Opaque Substitution.lift.
Qed.

Lemma cr_subst_bound_gt:
  forall x k n,
  k < n ->
  subst x k (bound n) = bound (pred n).
Proof.
  Transparent Substitution.subst.
  Transparent Substitution.inst_rec.
  intros.
  unfold Substitution.subst, Substitution.inst_rec, Substitution.traverse;
    simpl.
  destruct (le_gt_dec k n) as [ ? | ? ]; try lia.
  remember (n - k) as m.
  destruct m; try lia.
  destruct m; simpl;
    destruct (le_gt_dec k (n - 1));
    rewrite <- bound_var_equality_stuff; f_equal; lia.
  Opaque Substitution.subst.
  Opaque Substitution.inst_rec.
Qed.

(* Substituting for a variable which was just introduced by a lifting is the
   same as lifting by one less. This is [subst_lift_simplification], but proved
   by hand rather than by the [sigma] tactic. *)

Lemma cr_subst_lift_simplification:
  forall (e y: term) i p k,
  p <= i + k ->
  k <= p ->
  subst y p (lift (S i) k e) = lift i k e.
Proof.
  induction e; intros.
  - destruct (le_gt_dec k n).
    + rewrite cr_lift_bound_ge by lia.
      rewrite cr_lift_bound_ge by lia.
      rewrite cr_subst_bound_gt by lia.
      f_equal; lia.
    + rewrite cr_lift_bound_lt by lia.
      rewrite cr_lift_bound_lt by lia.
      rewrite cr_subst_bound_lt by lia.
      reflexivity.
  - rewrite cr_lift_abstraction.
    rewrite cr_subst_abstraction.
    rewrite cr_lift_abstraction.
    f_equal.
    apply IHe; lia.
  - rewrite cr_lift_application.
    rewrite cr_subst_application.
    rewrite cr_lift_application.
    f_equal.
    + apply IHe1; lia.
    + apply IHe2; lia.
Qed.

(* Lifting commutes with substitution. *)

Lemma cr_lift_subst_generalized:
  forall (b x: term) i j k,
  lift i (j + k) (subst x j b) =
    subst (lift i k x) j (lift i (S (j + k)) b).
Proof.
  induction b; intros.
  - destruct (lt_eq_lt_dec n j) as [ [ ? | ? ] | ? ].
    + rewrite cr_subst_bound_lt by lia.
      rewrite cr_lift_bound_lt by lia.
      rewrite cr_lift_bound_lt by lia.
      rewrite cr_subst_bound_lt by lia.
      reflexivity.
    + subst.
      rewrite cr_subst_bound_eq.
      rewrite cr_lift_bound_lt by lia.
      rewrite cr_subst_bound_eq.
      symmetry.
      apply lift_lift_permutation with (l := k).
      lia.
    + rewrite cr_subst_bound_gt by lia.
      destruct (le_gt_dec (S (j + k)) n).
      * rewrite cr_lift_bound_ge by lia.
        rewrite cr_lift_bound_ge by lia.
        rewrite cr_subst_bound_gt by lia.
        f_equal; lia.
      * rewrite cr_lift_bound_lt by lia.
        rewrite cr_lift_bound_lt by lia.
        rewrite cr_subst_bound_gt by lia.
        reflexivity.
  - rewrite cr_subst_abstraction.
    rewrite cr_lift_abstraction.
    rewrite cr_lift_abstraction.
    rewrite cr_subst_abstraction.
    f_equal.
    replace (S (j + k)) with (S j + k) by lia.
    replace (S (S j + k)) with (S (S j + k)) by lia.
    apply IHb.
  - rewrite cr_subst_application.
    rewrite cr_lift_application.
    rewrite cr_lift_application.
    rewrite cr_subst_application.
    f_equal.
    + apply IHb1.
    + apply IHb2.
Qed.

Lemma cr_lift_subst:
  forall i k (x b: term),
  lift i k (subst x 0 b) = subst (lift i k x) 0 (lift i (S k) b).
Proof.
  intros.
  apply cr_lift_subst_generalized with (j := 0).
Qed.

(* Substitution commutes with lifting. *)

Lemma cr_subst_lift_commute:
  forall (x y: term) j k l,
  l <= k ->
  subst y (j + k) (lift j l x) = lift j l (subst y k x).
Proof.
  induction x; intros.
  - destruct (le_gt_dec l n).
    + rewrite cr_lift_bound_ge by lia.
      destruct (lt_eq_lt_dec n k) as [ [ ? | ? ] | ? ].
      * rewrite cr_subst_bound_lt by lia.
        rewrite cr_subst_bound_lt by lia.
        rewrite cr_lift_bound_ge by lia.
        reflexivity.
      * subst.
        rewrite cr_subst_bound_eq.
        rewrite cr_subst_bound_eq.
        rewrite lift_lift_simplification by lia.
        reflexivity.
      * rewrite cr_subst_bound_gt by lia.
        rewrite cr_subst_bound_gt by lia.
        rewrite cr_lift_bound_ge by lia.
        f_equal; lia.
    + rewrite cr_lift_bound_lt by lia.
      rewrite cr_subst_bound_lt by lia.
      rewrite cr_subst_bound_lt by lia.
      rewrite cr_lift_bound_lt by lia.
      reflexivity.
  - rewrite cr_lift_abstraction.
    rewrite cr_subst_abstraction.
    rewrite cr_subst_abstraction.
    rewrite cr_lift_abstraction.
    f_equal.
    replace (S (j + k)) with (j + S k) by lia.
    apply IHx; lia.
  - rewrite cr_lift_application.
    rewrite cr_subst_application.
    rewrite cr_subst_application.
    rewrite cr_lift_application.
    f_equal.
    + apply IHx1; lia.
    + apply IHx2; lia.
Qed.

(* Substitution commutes with substitution. *)

Lemma cr_subst_subst_generalized:
  forall (b x y: term) j k,
  subst y (j + k) (subst x j b) =
    subst (subst y k x) j (subst y (S (j + k)) b).
Proof.
  induction b; intros.
  - destruct (lt_eq_lt_dec n j) as [ [ ? | ? ] | ? ].
    + rewrite cr_subst_bound_lt by lia.
      rewrite cr_subst_bound_lt by lia.
      rewrite cr_subst_bound_lt by lia.
      rewrite cr_subst_bound_lt by lia.
      reflexivity.
    + subst.
      rewrite cr_subst_bound_eq.
      rewrite cr_subst_bound_lt by lia.
      rewrite cr_subst_bound_eq.
      apply cr_subst_lift_commute with (l := 0).
      lia.
    + rewrite cr_subst_bound_gt by lia.
      destruct (lt_eq_lt_dec n (S (j + k))) as [ [ ? | ? ] | ? ].
      * rewrite cr_subst_bound_lt by lia.
        rewrite cr_subst_bound_lt by lia.
        rewrite cr_subst_bound_gt by lia.
        reflexivity.
      * subst.
        rewrite cr_subst_bound_eq.
        rewrite cr_subst_bound_eq.
        simpl pred.
        replace (j + k - 0) with (j + k) by lia.
        rewrite cr_subst_lift_simplification by lia.
        reflexivity.
      * rewrite cr_subst_bound_gt by lia.
        rewrite cr_subst_bound_gt by lia.
        rewrite cr_subst_bound_gt by lia.
        f_equal; lia.
  - rewrite cr_subst_abstraction.
    rewrite cr_subst_abstraction.
    rewrite cr_subst_abstraction.
    rewrite cr_subst_abstraction.
    f_equal.
    replace (S (j + k)) with (S j + k) by lia.
    apply IHb.
  - rewrite cr_subst_application.
    rewrite cr_subst_application.
    rewrite cr_subst_application.
    rewrite cr_subst_application.
    f_equal.
    + apply IHb1.
    + apply IHb2.
Qed.

Lemma cr_subst_subst:
  forall (y: term) k (x b: term),
  subst y k (subst x 0 b) = subst (subst y k x) 0 (subst y (S k) b).
Proof.
  intros.
  apply cr_subst_subst_generalized with (j := 0).
Qed.

(* Parallel reduction, in the sense of Tait and Martin-Lof. *)

Inductive pbeta: relation term :=
  | pbeta_bound:
    forall n,
    pbeta (bound n) (bound n)
  | pbeta_abstraction:
    forall t b1 b2,
    pbeta b1 b2 ->
    pbeta (abstraction t b1) (abstraction t b2)
  | pbeta_application:
    forall f1 f2 x1 x2,
    pbeta f1 f2 ->
    pbeta x1 x2 ->
    pbeta (application f1 x1) (application f2 x2)
  | pbeta_beta:
    forall t b1 b2 x1 x2,
    pbeta b1 b2 ->
    pbeta x1 x2 ->
    pbeta (application (abstraction t b1) x1) (subst x2 0 b2).

Local Hint Constructors pbeta: cps.

Lemma pbeta_refl:
  forall e,
  pbeta e e.
Proof.
  induction e; auto with cps.
Qed.

Local Hint Resolve pbeta_refl: cps.

Lemma pbeta_lift:
  forall e f,
  pbeta e f ->
  forall i k,
  pbeta (lift i k e) (lift i k f).
Proof.
  induction 1; intros.
  - apply pbeta_refl.
  - do 2 rewrite cr_lift_abstraction.
    apply pbeta_abstraction.
    apply IHpbeta.
  - do 2 rewrite cr_lift_application.
    apply pbeta_application.
    + apply IHpbeta1.
    + apply IHpbeta2.
  - rewrite cr_lift_application.
    rewrite cr_lift_abstraction.
    rewrite cr_lift_subst.
    apply pbeta_beta.
    + apply IHpbeta1.
    + apply IHpbeta2.
Qed.

Lemma pbeta_subst:
  forall b1 b2,
  pbeta b1 b2 ->
  forall x1 x2,
  pbeta x1 x2 ->
  forall k,
  pbeta (subst x1 k b1) (subst x2 k b2).
Proof.
  induction 1; intros.
  - destruct (lt_eq_lt_dec k n) as [ [ ? | ? ] | ? ].
    + do 2 (rewrite cr_subst_bound_gt; auto).
      apply pbeta_refl.
    + subst.
      do 2 rewrite cr_subst_bound_eq.
      now apply pbeta_lift.
    + do 2 (rewrite cr_subst_bound_lt; auto).
      apply pbeta_refl.
  - do 2 rewrite cr_subst_abstraction.
    apply pbeta_abstraction.
    now apply IHpbeta.
  - do 2 rewrite cr_subst_application.
    apply pbeta_application.
    + now apply IHpbeta1.
    + now apply IHpbeta2.
  - rewrite cr_subst_application.
    rewrite cr_subst_abstraction.
    rewrite cr_subst_subst.
    apply pbeta_beta.
    + now apply IHpbeta1.
    + now apply IHpbeta2.
Qed.

(* The complete development of a term. *)

Fixpoint cr_dev (e: term): term :=
  match e with
  | bound n =>
    bound n
  | abstraction t b =>
    abstraction t (cr_dev b)
  | application (abstraction t b) x =>
    subst (cr_dev x) 0 (cr_dev b)
  | application f x =>
    application (cr_dev f) (cr_dev x)
  end.

Lemma pbeta_triangle:
  forall e f,
  pbeta e f ->
  pbeta f (cr_dev e).
Proof.
  induction 1; simpl.
  - apply pbeta_bound.
  - now apply pbeta_abstraction.
  - destruct f1.
    + now apply pbeta_application.
    + dependent destruction H.
      dependent destruction IHpbeta1.
      apply pbeta_beta.
      * assumption.
      * assumption.
    + now apply pbeta_application.
  - now apply pbeta_subst.
Qed.

Lemma pbeta_has_diamond:
  diamond pbeta.
Proof.
  intros x y ? z ?.
  exists (cr_dev x).
  - now apply pbeta_triangle.
  - now apply pbeta_triangle.
Qed.

Lemma r_pbeta_has_diamond:
  diamond r(pbeta).
Proof.
  destruct 1; destruct 1.
  - rename y0 into z.
    destruct pbeta_has_diamond with x y z as (w, ?, ?); auto.
    exists w; auto with cps.
  - exists y; auto with cps.
  - exists y; auto with cps.
  - exists x; auto with cps.
Qed.

Lemma pbeta_is_confluent:
  confluent pbeta.
Proof.
  assert (diamond t(r(pbeta))).
  - apply transitive_closure_preserves_diagram; auto with cps.
    exact r_pbeta_has_diamond.
  - intros x y ? z ?.
    destruct H with x y z as (w, ?, ?).
    + apply r_and_t_closures_commute.
      apply rt_characterization.
      assumption.
    + apply r_and_t_closures_commute.
      apply rt_characterization.
      assumption.
    + exists w.
      * apply rt_characterization.
        apply r_and_t_closures_commute.
        assumption.
      * apply rt_characterization.
        apply r_and_t_closures_commute.
        assumption.
Qed.

Lemma full_implies_pbeta:
  inclusion full pbeta.
Proof.
  induction 1.
  - apply pbeta_beta; apply pbeta_refl.
  - now apply pbeta_abstraction.
  - apply pbeta_application; auto with cps.
  - apply pbeta_application; auto with cps.
Qed.

Lemma rt_full_abstraction:
  forall t b1 b2,
  rt(full) b1 b2 ->
  rt(full) (abstraction t b1) (abstraction t b2).
Proof.
  induction 1.
  - apply rt_step.
    now apply full_abstraction.
  - apply rt_refl.
  - now apply rt_trans with (abstraction t y).
Qed.

Lemma rt_full_application_left:
  forall f1 f2 x,
  rt(full) f1 f2 ->
  rt(full) (application f1 x) (application f2 x).
Proof.
  induction 1.
  - apply rt_step.
    now apply full_application_left.
  - apply rt_refl.
  - now apply rt_trans with (application y x).
Qed.

Lemma rt_full_application_right:
  forall f x1 x2,
  rt(full) x1 x2 ->
  rt(full) (application f x1) (application f x2).
Proof.
  induction 1.
  - apply rt_step.
    now apply full_application_right.
  - apply rt_refl.
  - now apply rt_trans with (application f y).
Qed.

Lemma pbeta_implies_rt_full:
  inclusion pbeta rt(full).
Proof.
  induction 1.
  - apply rt_refl.
  - now apply rt_full_abstraction.
  - apply rt_trans with (application f2 x1).
    + now apply rt_full_application_left.
    + now apply rt_full_application_right.
  - apply rt_trans with (application (abstraction t b2) x2).
    + apply rt_trans with (application (abstraction t b1) x2).
      * now apply rt_full_application_right.
      * apply rt_full_application_left.
        now apply rt_full_abstraction.
    + apply rt_step.
      apply full_beta.
Qed.

Lemma rt_full_and_rt_pbeta_coincide:
  forall e f,
  rt(full) e f <-> rt(pbeta) e f.
Proof.
  split; induction 1.
  - apply rt_step.
    now apply full_implies_pbeta.
  - apply rt_refl.
  - now apply rt_trans with y.
  - now apply pbeta_implies_rt_full.
  - apply rt_refl.
  - now apply rt_trans with y.
Qed.

Theorem full_is_confluent:
  confluent full.
Proof.
  intros x y ? z ?.
  apply rt_full_and_rt_pbeta_coincide in H.
  apply rt_full_and_rt_pbeta_coincide in H0.
  destruct pbeta_is_confluent with x y z as (w, ?, ?); auto.
  exists w.
  - now apply rt_full_and_rt_pbeta_coincide.
  - now apply rt_full_and_rt_pbeta_coincide.
Qed.

Corollary full_is_church_rosser:
  church_rosser full.
Proof.
  apply confluence_implies_church_rosser.
  exact full_is_confluent.
Qed.

Lemma rt_full_from_normal:
  forall e,
  normal full e ->
  forall f,
  rt(full) e f ->
  e = f.
Proof.
  intros e ? f ?.
  induction H0.
  - exfalso.
    now apply H with y.
  - reflexivity.
  - assert (x = y) by auto.
    subst.
    apply IHclos_refl_trans2.
    assumption.
Qed.

Corollary uniqueness_of_full_normal_form:
  forall e f,
  rst(full) e f ->
  normal full e ->
  normal full f ->
  e = f.
Proof.
  intros.
  destruct full_is_church_rosser with e f as (z, ?, ?); auto.
  assert (e = z) by now apply rt_full_from_normal.
  assert (f = z) by now apply rt_full_from_normal.
  congruence.
Qed.

(* Now, both sides of an instance of the eta-v rule may be normal forms. *)

Lemma cr_normal_bound:
  forall n,
  normal full (bound n).
Proof.
  intros n b ?.
  inversion H.
Qed.

Lemma cr_normal_eta_expansion:
  forall t n,
  normal full (abstraction t (application (bound (S n)) (bound 0))).
Proof.
  intros t n b ?.
  dependent destruction H.
  dependent destruction H.
  - inversion H.
  - inversion H.
Qed.

(* The statement below is, verbatim, the one which was left admitted above. *)

Check (forall e1 e2,
       anf e1 e2 ->
       rst(full) e1 e2).

(* REFUTATION *)
Local Goal
  (forall e1 e2,
   anf e1 e2 ->
   rst(full) e1 e2) -> False.
Proof.
  intros H.
  (* We take V to be the variable 1, which is a value, and is not free at 0. *)
  assert (rst(full) (ABS (base) (APP (bound 1) (bound 0))) (bound 1)) as H1.
  - apply H.
    apply anf_etav.
    + apply value_bound.
    + apply not_free_bound.
      lia.
  - assert (ABS (base) (APP (bound 1) (bound 0)) = bound 1).
    + apply uniqueness_of_full_normal_form.
      * assumption.
      * apply (cr_normal_eta_expansion _ 0).
      * apply cr_normal_bound.
    + discriminate.
Qed.
