(******************************************************************************)
(*   Copyright (c) 2019--2024 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import List.
Require Import Arith.
Require Import Relations.
Require Import Morphisms.

Set Implicit Arguments.
Import ListNotations.

Local Generalizable Variables X Y.

Inductive substitution {Y}: Type :=
  | subst_ids
  | subst_lift (i: nat)
  | subst_app (ys: list Y) (s: substitution)
  | subst_comp (s: substitution) (t: substitution)
  | subst_upn (i: nat) (s: substitution).

Global Notation subst_drop i :=
  (subst_comp (subst_lift i)).

Global Notation subst_cons y :=
  (subst_app [y]).

Class dbVar Y: Type :=
  var: nat -> Y.

Class dbTraverse X Y: Type :=
  traverse: (nat -> nat -> Y) -> (nat -> X -> X).

Global Instance nat_dbVar: dbVar nat :=
  id.

Global Instance nat_dbTraverse: dbTraverse nat nat :=
  fun f k n => f k n.

Section Core.

  Context {X: Type}.
  Context {Y: Type}.

  Context {vY: dbVar Y}.

  Definition lift_fun i k n: Y :=
    if le_gt_dec k n then
      var (i + n)
    else
      var n.

  Context {tYY: dbTraverse X Y}.

  Definition lift i k: X -> X :=
    traverse (lift_fun i) k.

  Context {tXY: dbTraverse Y Y}.

  Fixpoint inst_fun s: nat -> nat -> Y :=
    fun k n =>
      if le_gt_dec k n then
        match s with
        | subst_ids =>
          var n
        | subst_lift i =>
          var (i + n)
        | subst_app ys s =>
          match nth_error ys (n - k) with
          | Some y => traverse (lift_fun k) 0 y
          | None => inst_fun s k (n - length ys)
          end
        | subst_comp s t =>
          traverse (inst_fun t) k (inst_fun s k n)
        | subst_upn i s =>
          inst_fun s (i + k) n
        end
      else
        var n.

  (* Local Goal
    forall s k n,
    inst_fun (subst_app [] s) k n =
      if le_gt_dec k n then
        inst_fun s k n
      else
        var n.
  Proof.
    intros; simpl.
    destruct le_gt_dec.
    + remember (n - k) as o.
      destruct o; simpl.
      * now replace (n - 0) with n by lia.
      * now replace (n - 0) with n by lia.
    + reflexivity.
  Qed. *)

  (* Local Goal
    forall y ys s k n,
    inst_fun (subst_app (y::ys) s) k n =
      if le_gt_dec k n then
        if Nat.eq_dec k n then
          traverse (lift_fun k) 0 y
        else
          inst_fun (subst_app ys s) k (n - 1)
      else
        var n.
  Proof.
    intros; simpl.
    destruct le_gt_dec.
    - destruct Nat.eq_dec.
      + replace (n - k) with 0 by lia.
        now simpl.
      + remember (n - k) as o.
        destruct o; try lia.
        destruct le_gt_dec; try lia.
        simpl.
        replace (n - 1 - k) with o by lia.
        replace (n - 1 - length ys) with (n - S (length ys)) by lia.
        reflexivity.
    - reflexivity.
  Qed. *)

  Definition inst_rec (s: substitution): nat -> X -> X :=
    traverse (inst_fun s).

  Definition subst (y: Y) (k: nat): X -> X :=
    inst_rec (subst_cons y subst_ids) k.

  Definition inst (s: substitution): X -> X :=
    inst_rec s 0.

  #[nonuniform]
  Global Coercion inst_rec: substitution >-> Funclass.

  Definition smap (s: substitution) (k: nat): list X -> list X :=
    fold_right (fun t ts => s k t :: ts) [].

  Definition bsmap (s: substitution) (k: nat): list X -> list X :=
    fold_right (fun t ts => s (length ts + k) t :: ts) [].

  Class dbVarLaws := {
    traverse_var:
      forall f k n,
      traverse f k (var n) = f k n
  }.

  Implicit Types x: X.

  Class dbTraverseLaws := {
    traverse_ids:
      forall f,
      (forall k n, f k n = var n) ->
      forall k x,
      traverse f k x = x;
    traverse_inj:
      forall f g,
      (forall k x, traverse f k x = traverse g k x) ->
      forall k n,
      f k n = g k n;
    traverse_ext:
      forall f g k j,
      (forall l n, f (l + k) n = g (l + j) n) ->
      forall x,
      traverse f k x = traverse g j x;
    traverse_fun:
      forall f g k x,
      traverse f k (traverse g k x) =
        traverse (fun j n => traverse f j (g j n)) k x
  }.

End Core.

Local Tactic Notation "simplify" "decidable" "cases" :=
  repeat progress match goal with
  | |- context H [le_gt_dec ?m ?n] =>
    (destruct (le_gt_dec m n) as [ ? | _ ];
      [ exfalso; lia | idtac ]) +
    (destruct (le_gt_dec m n) as [ _ | ? ];
      [ idtac | exfalso; lia ])
  | |- context H [Nat.eq_dec ?m ?n] =>
    (destruct (Nat.eq_dec m n) as [ ? | _ ];
      [ exfalso; lia | idtac ]) +
    (destruct (Nat.eq_dec m n) as [ _ | ? ];
      [ idtac | exfalso; lia ])
  end.

Section DeBruijn.

  Definition subst_equiv {Y} (s: substitution) (t: substitution): Prop :=
    forall X: Type,
    forall vY: @dbVar Y,
    forall tXY: @dbTraverse X Y,
    forall tYY: @dbTraverse Y Y,
    forall vYLaws: @dbVarLaws Y vY tYY,
    forall tXYLaws: @dbTraverseLaws X Y vY tXY tYY,
    forall tYYLaws: @dbTraverseLaws Y Y vY tYY tYY,
    forall (k: nat) (x: X),
    inst_rec s k x = inst_rec t k x.

  Variable X: Type.
  Variable Y: Type.

  Implicit Types x: X.
  Implicit Types y: Y.
  Implicit Types s t u v: @substitution Y.
  Implicit Types n m i k j l: nat.

  Global Instance subst_app_proper:
    Proper (eq ==> @subst_equiv Y ==> @subst_equiv Y) subst_app.
  Proof.
    intros ys _ () s t ? Z ? ? ? ? ? ? k x.
    apply traverse_ext; intros; simpl.
    destruct (le_gt_dec (l + k) n).
    - destruct (nth_error ys (n - (l + k))).
      + reflexivity.
      + apply traverse_inj; intros.
        now apply H.
    - reflexivity.
  Qed.

  Global Instance subst_comp_proper:
    Proper (@subst_equiv Y ==> @subst_equiv Y ==> @subst_equiv Y) subst_comp.
  Proof.
    intros s t ? u v ? Z ? ? ? ? ? ? k x.
    apply traverse_ext; intros; simpl.
    destruct (le_gt_dec (l + k) n).
    - rewrite traverse_inj with (g := inst_fun t).
      + apply traverse_ext; intros.
        apply traverse_inj; intros.
        now apply H0.
      + intros.
        now apply H.
    - reflexivity.
  Qed.

  Global Instance subst_upn_proper:
    Proper (eq ==> @subst_equiv Y ==> @subst_equiv Y) subst_upn.
  Proof.
    intros i _ () s t ? Z ? ? ? ? ? ? k x.
    apply traverse_ext; intros; simpl.
    destruct (le_gt_dec (l + k) n).
    - apply traverse_inj; intros.
      now apply H.
    - reflexivity.
  Qed.

  Global Instance subst_equivalence:
    Equivalence (@subst_equiv Y).
  Proof.
    split; repeat intro.
    - congruence.
    - symmetry.
      now apply H.
    - transitivity (y k x0).
      + now apply H.
      + now apply H0.
  Qed.

  Context {vY: dbVar Y}.
  Context {tYY: dbTraverse Y Y}.
  Context {tXY: dbTraverse X Y}.
  Context {vYLaws: @dbVarLaws Y vY tYY}.
  Context {tYYLaws: @dbTraverseLaws Y Y vY tYY tYY}.
  Context {tXYLaws: @dbTraverseLaws X Y vY tXY tYY}.

  Global Instance inst_proper:
    Proper (@subst_equiv Y ==> eq ==> eq) inst.
  Proof.
    intros s t ? x _ ().
    now apply H.
  Qed.

  (* ---------------------------------------------------------------------- *)

  Lemma sigma_lift_unfold:
    forall i k x,
    lift i k x = subst_lift i k x.
  Proof.
    auto.
  Qed.

  Lemma sigma_subst_unfold:
    forall y k x,
    subst y k x = subst_cons y subst_ids k x.
  Proof.
    auto.
  Qed.

  Local Lemma sigma_bvar_simpl:
    forall s k n,
    n < k ->
    inst_fun s k n = var n.
  Proof.
    intros.
    destruct s; simpl.
    - now simplify decidable cases.
    - now simplify decidable cases.
    - now simplify decidable cases.
    - now simplify decidable cases.
    - now simplify decidable cases.
  Qed.

  Local Lemma sigma_lift_zero:
    forall k x,
    subst_lift 0 k x = x.
  Proof.
    intros.
    apply traverse_ids.
    clear k x; intros.
    unfold lift_fun; simpl.
    now destruct (le_gt_dec k n).
  Qed.

  Local Lemma sigma_ids_simpl:
    forall k x,
    subst_ids k x = x.
  Proof.
    intros.
    apply traverse_ids.
    clear k x; simpl; intros.
    now destruct (le_gt_dec k n).
  Qed.

  Local Lemma sigma_upn_simpl:
    forall i k s x,
    subst_upn i s k x = s (k + i) x.
  Proof.
    intros.
    apply traverse_ext; intros.
    simpl.
    destruct (le_gt_dec (l + k) n).
    - f_equal; lia.
    - now rewrite sigma_bvar_simpl by lia.
  Qed.

  Local Lemma sigma_inst_comp:
    forall s t k x,
    subst_comp s t k x = t k (s k x).
  Proof.
    intros.
    unfold inst_rec; simpl.
    rewrite traverse_fun.
    apply traverse_ext; intros.
    destruct (le_gt_dec (l + k) n).
    - reflexivity.
    - rewrite sigma_bvar_simpl by lia.
      rewrite traverse_var.
      now rewrite sigma_bvar_simpl by lia.
  Qed.

  (* Composing two liftings, when the second one happens entirely below the
     region introduced by the first one, is the same as a single lifting. *)
  Local Lemma sigma_lift_lift_simpl:
    forall i j k (y: Y),
    k <= j ->
    traverse (lift_fun i) k (traverse (lift_fun j) 0 y) =
      traverse (lift_fun (i + j)) 0 y.
  Proof.
    intros.
    transitivity (traverse (lift_fun i) k
      (traverse (fun m n => lift_fun j (m - k) n) k y)).
    - f_equal.
      apply traverse_ext; intros.
      replace (l + k - k) with (l + 0) by lia.
      reflexivity.
    - rewrite traverse_fun.
      apply traverse_ext; intros.
      replace (l + k - k) with l by lia.
      destruct (le_gt_dec l n).
      + replace (lift_fun j l n) with (var (j + n): Y) by
          (unfold lift_fun; now simplify decidable cases).
        rewrite traverse_var.
        unfold lift_fun; simplify decidable cases.
        f_equal; lia.
      + replace (lift_fun j l n) with (var n: Y) by
          (unfold lift_fun; now simplify decidable cases).
        rewrite traverse_var.
        unfold lift_fun; simplify decidable cases.
        reflexivity.
  Qed.

  (* If a substitution commutes with a lifting at the level of variables, then
     it commutes with it at the level of terms, in any syntax. *)
  Local Lemma sigma_lift_inst_reduce:
    forall (Z: Type) (tZY: @dbTraverse Z Y) (HZ: @dbTraverseLaws Z Y vY tZY tYY),
    forall (s: @substitution Y) i k j,
    k <= j ->
    (forall k' j' n,
       k' <= j' ->
       k' <= n ->
       traverse (lift_fun i) k' (inst_fun s j' n) = inst_fun s (i + j') (i + n)) ->
    forall z: Z,
    @traverse Z Y tZY (lift_fun i) k (@traverse Z Y tZY (inst_fun s) j z) =
      @traverse Z Y tZY (inst_fun s) (i + j) (@traverse Z Y tZY (lift_fun i) k z).
  Proof.
    intros Z tZY HZ s i k j Hkj Hpt z.
    transitivity (@traverse Z Y tZY (lift_fun i) k
      (@traverse Z Y tZY (fun m n => inst_fun s (m + (j - k)) n) k z)).
    { f_equal.
      apply (@traverse_ext Z Y vY tZY tYY HZ); intros l n.
      replace (l + k + (j - k)) with (l + j) by lia.
      reflexivity. }
    transitivity (@traverse Z Y tZY (fun m n => inst_fun s (m + (i + j - k)) n) k
      (@traverse Z Y tZY (lift_fun i) k z)).
    2:{ apply (@traverse_ext Z Y vY tZY tYY HZ); intros l n.
        replace (l + k + (i + j - k)) with (l + (i + j)) by lia.
        reflexivity. }
    do 2 rewrite (@traverse_fun Z Y vY tZY tYY HZ).
    apply (@traverse_ext Z Y vY tZY tYY HZ); intros l n.
    replace (l + k + (j - k)) with (l + j) by lia.
    destruct (le_gt_dec (l + k) n).
    - replace (lift_fun i (l + k) n) with (var (i + n): Y) by
        (unfold lift_fun; now simplify decidable cases).
      rewrite traverse_var.
      replace (l + k + (i + j - k)) with (i + (l + j)) by lia.
      apply Hpt; lia.
    - replace (lift_fun i (l + k) n) with (var n: Y) by
        (unfold lift_fun; now simplify decidable cases).
      rewrite traverse_var.
      rewrite sigma_bvar_simpl with (k := l + j) by lia.
      rewrite traverse_var.
      unfold lift_fun; simplify decidable cases.
      symmetry; apply sigma_bvar_simpl; lia.
  Qed.

  (* Liftings commute with substitutions, at the level of variables. *)
  Local Lemma sigma_lift_inst_fun_commute:
    forall s i k j n,
    k <= j ->
    k <= n ->
    traverse (lift_fun i) k (inst_fun s j n) = inst_fun s (i + j) (i + n).
  Proof.
    intros s i.
    induction s as [ | q | ys s IHs | s1 IHs1 s2 IHs2 | q s IHs ];
      intros k j n Hkj Hkn; simpl.
    (* Case: subst_ids. *)
    - destruct (le_gt_dec j n); simplify decidable cases;
        rewrite traverse_var; unfold lift_fun;
        simplify decidable cases; reflexivity.
    (* Case: subst_lift. *)
    - destruct (le_gt_dec j n); simplify decidable cases;
        rewrite traverse_var; unfold lift_fun;
        simplify decidable cases; f_equal; lia.
    (* Case: subst_app. *)
    - destruct (le_gt_dec j n); simplify decidable cases.
      + replace (i + n - (i + j)) with (n - j) by lia.
        destruct (nth_error ys (n - j)) eqn:?.
        * apply sigma_lift_lift_simpl; lia.
        * apply nth_error_None in Heqo.
          replace (i + n - length ys) with (i + (n - length ys)) by lia.
          apply IHs; lia.
      + rewrite traverse_var; unfold lift_fun.
        simplify decidable cases; reflexivity.
    (* Case: subst_comp. *)
    - destruct (le_gt_dec j n); simplify decidable cases.
      + rewrite (@sigma_lift_inst_reduce Y tYY tYYLaws s2 i k j Hkj IHs2).
        f_equal.
        apply IHs1; lia.
      + rewrite traverse_var; unfold lift_fun.
        simplify decidable cases; reflexivity.
    (* Case: subst_upn. *)
    - destruct (le_gt_dec j n); simplify decidable cases.
      + replace (q + (i + j)) with (i + (q + j)) by lia.
        apply IHs; lia.
      + rewrite traverse_var; unfold lift_fun.
        simplify decidable cases; reflexivity.
  Qed.

  Local Lemma sigma_lift_inst_commute:
    forall s i k j x,
    k <= j ->
    subst_lift i k (s j x) = s (i + j) (subst_lift i k x).
  Proof.
    intros.
    apply (@sigma_lift_inst_reduce X tXY tXYLaws s i k j H).
    intros; now apply sigma_lift_inst_fun_commute.
  Qed.

End DeBruijn.

Global Instance nat_dbVarLaws: dbVarLaws.
Proof.
  split; intros.
  reflexivity.
Qed.

Global Instance nat_dbTraverseLaws: dbTraverseLaws.
Proof.
  split; intros.
  - apply H.
  - apply H.
  - apply H with (l := 0).
  - reflexivity.
Qed.

Section Sigma.

  Variable X: Type.
  Variable Y: Type.

  Implicit Types x: X.
  Implicit Types y: Y.
  Implicit Types s t u v: @substitution Y.
  Implicit Types n m i k j l: nat.

  Context {vY: dbVar Y}.
  Context {tYY: dbTraverse Y Y}.
  Context {tXY: dbTraverse X Y}.
  Context {vYLaws: @dbVarLaws Y vY tYY}.
  Context {tYYLaws: @dbTraverseLaws Y Y vY tYY tYY}.
  Context {tXYLaws: @dbTraverseLaws X Y vY tXY tYY}.

  (* Replace de Bruijn substitution notation to the default instantiation. *)

  Lemma subst_Inst:
    forall s k x,
    s k x = inst (subst_upn k s) x.
  Proof.
    intros.
    unfold inst.
    now rewrite sigma_upn_simpl by auto.
  Qed.

  (* Id: x[I] = x *)
  Lemma subst_Id:
    forall x,
    inst subst_ids x = x.
  Proof.
    intros.
    now apply sigma_ids_simpl.
  Qed.

  (* FVarCons: 0[y, s] = y *)
  Lemma subst_FVarCons:
    forall s n y ys,
    n = 0 ->
    inst (subst_app (y :: ys) s) (var n) = y.
  Proof.
    intros.
    unfold inst, inst_rec.
    rewrite traverse_var.
    subst; simpl.
    apply traverse_ids; intros.
    unfold lift_fun.
    now destruct (le_gt_dec k n).
  Qed.

  (* RVarCons: (1+n)[y, s] = n[s] *)
  Lemma subst_RVarCons:
    forall s y ys n,
    n > 0 ->
    inst (subst_app (y :: ys) s) (var n) = inst (subst_app ys s) (var (n - 1)).
  Proof.
    intros.
    unfold inst, inst_rec.
    do 2 rewrite traverse_var; simpl.
    destruct n; simpl.
    - exfalso.
      inversion H.
    - now repeat rewrite Nat.sub_0_r.
  Qed.

  (* New rule! *)
  Lemma subst_VarApp:
    forall s ys n,
    n >= length ys ->
    inst (subst_app ys s) (var n) = inst s (var (n - length ys)).
  Proof.
    intros.
    unfold inst, inst_rec.
    do 2 rewrite traverse_var; simpl.
    rewrite Nat.sub_0_r.
    apply nth_error_None in H.
    now rewrite H.
  Qed.

  (* VarShift1: n[S] = 1+n *)
  Lemma subst_VarShift1:
    forall i n,
    inst (subst_lift i) (var n) = var (i + n).
  Proof.
    intros.
    unfold inst, inst_rec.
    now rewrite traverse_var.
  Qed.

  (* VarShift2: n[S o s] = (1+n)[s] *)
  Lemma subst_VarShift2:
    forall s i n,
    inst (subst_comp (subst_lift i) s) (var n) = inst s (var (i + n)).
  Proof.
    intros.
    unfold inst, inst_rec.
    do 2 rewrite traverse_var; simpl.
    now rewrite traverse_var.
  Qed.

  (* FVarLift1: 0[U(s)] = 0 *)
  Lemma subst_FVarLift1:
    forall n i s,
    i > n ->
    inst (subst_upn i s) (var n) = var n.
  Proof.
    intros.
    unfold inst, inst_rec.
    rewrite traverse_var; simpl.
    rewrite Nat.add_0_r.
    now rewrite sigma_bvar_simpl by lia.
  Qed.

  (* FVarLift2: 0[U(s) o t] = 0[t] *)
  Lemma subst_FVarLift2:
    forall s t i n,
    i > n ->
    inst (subst_comp (subst_upn i s) t) (var n) = inst t (var n).
  Proof.
    intros.
    unfold inst, inst_rec.
    do 2 rewrite traverse_var; simpl.
    rewrite Nat.add_0_r.
    rewrite sigma_bvar_simpl by lia.
    now rewrite traverse_var.
  Qed.

  (* RVarLift1: (1+n)[U(s)] = n[s o S] *)
  Lemma subst_RVarLift1:
    forall i s n,
    i <= n ->
    inst (subst_upn i s) (var n) =
      inst (subst_comp s (subst_lift i)) (var (n - i)).
  Proof.
    intros.
    unfold inst.
    rewrite sigma_inst_comp by auto.
    rewrite sigma_lift_inst_commute by auto.
    unfold inst_rec.
    do 2 rewrite traverse_var; simpl.
    rewrite traverse_var.
    f_equal; lia.
  Qed.

  (* RVarLift2: (1+n)[U(s) o t] = n[s o S o t] *)
  Lemma subst_RVarLift2:
    forall i s t n,
    i <= n ->
    inst (subst_comp (subst_upn i s) t) (var n) =
      inst (subst_comp s (subst_comp (subst_lift i) t)) (var (n - i)).
  Proof.
    intros.
    unfold inst.
    rewrite sigma_inst_comp by auto.
    fold (inst (subst_upn i s) (var n)).
    fold (inst t (inst (subst_upn i s) (var n))).
    rewrite subst_RVarLift1 by auto.
    unfold inst.
    now repeat rewrite sigma_inst_comp by auto.
  Qed.

  (* Clos: x[s][t] = x[s o t] *)
  Lemma subst_Clos:
    forall s t x,
    inst t (inst s x) = inst (subst_comp s t) x.
  Proof.
    intros.
    unfold inst.
    now rewrite sigma_inst_comp by auto.
  Qed.

  (* ---------------------------------------------------------------------- *)

  Local Notation "s ~ t" := (@subst_equiv Y s t)
    (at level 70, no associativity).

  (* ShiftZero (additional!): S^0 ~ I *)
  Lemma subst_ShiftZero:
    forall n,
    n = 0 ->
    subst_lift n ~ subst_ids.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    subst.
    rewrite sigma_lift_zero by auto.
    rewrite sigma_ids_simpl by auto.
    reflexivity.
  Qed.

  (* LiftZero (additional!): U^0(s) ~ s *)
  Lemma subst_LiftZero:
    forall n s,
    n = 0 ->
    subst_upn n s ~ s.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    subst.
    apply traverse_ext; simpl; intros.
    destruct (le_gt_dec (l + k) n).
    - reflexivity.
    - now rewrite sigma_bvar_simpl by lia.
  Qed.

  (* In order to check that two substitutions are equivalent, it is enough to
     check that they act in the same way over free variables. *)
  Local Lemma subst_equiv_intro:
    forall s t: @substitution Y,
    (forall (v: dbVar Y) (T: dbTraverse Y Y),
     @dbVarLaws Y v T ->
     @dbTraverseLaws Y Y v T T ->
     forall k n,
     k <= n ->
     @inst_fun Y v T s k n = @inst_fun Y v T t k n) ->
    s ~ t.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws.
    intros s t H Z v tZ T vL tZL tL k x.
    apply traverse_ext; intros l n.
    destruct (le_gt_dec (l + k) n).
    - now apply H.
    - rewrite sigma_bvar_simpl by lia.
      now rewrite sigma_bvar_simpl by lia.
  Qed.

  (* Simplification lemmas for [inst_fun], usable at any instance. *)

  Local Lemma sigma_inst_fun_lift:
    forall (v: dbVar Y) (T: dbTraverse Y Y) i k n,
    k <= n ->
    @inst_fun Y v T (subst_lift i) k n = @var Y v (i + n).
  Proof.
    intros; simpl.
    now simplify decidable cases.
  Qed.

  Local Lemma sigma_inst_fun_app:
    forall (v: dbVar Y) (T: dbTraverse Y Y) ys t k n,
    k <= n ->
    @inst_fun Y v T (subst_app ys t) k n =
      match nth_error ys (n - k) with
      | Some y => @traverse Y Y T (@lift_fun Y v k) 0 y
      | None => @inst_fun Y v T t k (n - length ys)
      end.
  Proof.
    intros; simpl.
    now simplify decidable cases.
  Qed.

  Local Lemma sigma_inst_fun_comp:
    forall (v: dbVar Y) (T: dbTraverse Y Y) s t k n,
    k <= n ->
    @inst_fun Y v T (subst_comp s t) k n =
      @traverse Y Y T (@inst_fun Y v T t) k (@inst_fun Y v T s k n).
  Proof.
    intros; simpl.
    now simplify decidable cases.
  Qed.

  Local Lemma sigma_inst_fun_upn:
    forall (v: dbVar Y) (T: dbTraverse Y Y) i s k n,
    k <= n ->
    @inst_fun Y v T (subst_upn i s) k n = @inst_fun Y v T s (i + k) n.
  Proof.
    intros; simpl.
    now simplify decidable cases.
  Qed.

  (* Applying a [subst_app] on top of a lifting which skips over the whole list
     simply drops the list. *)
  Local Lemma sigma_app_lift_absorb:
    forall (v: dbVar Y) (T: dbTraverse Y Y),
    @dbVarLaws Y v T ->
    @dbTraverseLaws Y Y v T T ->
    forall ys (t: @substitution Y) k (w: Y),
    @traverse Y Y T (@inst_fun Y v T (subst_app ys t)) k
      (@traverse Y Y T (@lift_fun Y v (length ys)) k w) =
    @traverse Y Y T (@inst_fun Y v T t) k w.
  Proof.
    intros v T vL TL ys t k w.
    rewrite (@traverse_fun Y Y v T T TL).
    apply (@traverse_ext Y Y v T T TL); intros l p.
    destruct (le_gt_dec (l + k) p).
    - replace (@lift_fun Y v (length ys) (l + k) p)
        with (@var Y v (length ys + p)) by
        (unfold lift_fun; now simplify decidable cases).
      rewrite traverse_var.
      rewrite sigma_inst_fun_app by lia.
      replace (nth_error ys (length ys + p - (l + k))) with (@None Y) by
        (symmetry; apply nth_error_None; lia).
      f_equal; lia.
    - replace (@lift_fun Y v (length ys) (l + k) p) with (@var Y v p) by
        (unfold lift_fun; now simplify decidable cases).
      rewrite traverse_var.
      rewrite sigma_bvar_simpl by lia.
      symmetry; apply sigma_bvar_simpl; lia.
  Qed.

  (* Concatenation of two [subst_app]s (this is [subst_AppApp], which we need
     to have available already at this point). *)
  Local Lemma sigma_app_app:
    forall s xs ys,
    subst_app xs (subst_app ys s) ~ subst_app (xs ++ ys) s.
  Proof.
    intros.
    apply subst_equiv_intro; intros v T vL TL k n Hkn; simpl.
    simplify decidable cases.
    destruct (le_gt_dec (length xs) (n - k)).
    - replace (nth_error xs (n - k)) with (@None Y) by
        (symmetry; apply nth_error_None; lia).
      rewrite nth_error_app2 by lia.
      replace (n - k - length xs) with (n - length xs - k) by lia.
      simplify decidable cases.
      rewrite app_length.
      replace (n - length xs - length ys) with (n - (length xs + length ys))
        by lia.
      reflexivity.
    - rewrite nth_error_app1 by lia.
      destruct (nth_error xs (n - k)) eqn:?.
      + reflexivity.
      + apply nth_error_None in Heqo; lia.
  Qed.

  (* This is [subst_LiftApp], which we need to have available already at this
     point in order to derive [subst_LiftEnv]. *)
  Local Lemma sigma_lift_app:
    forall n s ys t,
    n >= length ys ->
    subst_comp (subst_upn n s) (subst_app ys t) ~
      subst_app ys (subst_comp (subst_upn (n - length ys) s) t).
  Proof.
    intros.
    apply subst_equiv_intro; intros v T vL TL k m Hkm.
    rewrite sigma_inst_fun_comp by lia.
    rewrite sigma_inst_fun_upn by lia.
    rewrite sigma_inst_fun_app by lia.
    destruct (le_gt_dec (length ys) (m - k)).
    - replace (nth_error ys (m - k)) with (@None Y) by
        (symmetry; apply nth_error_None; lia).
      rewrite sigma_inst_fun_comp by lia.
      rewrite sigma_inst_fun_upn by lia.
      rewrite <- (sigma_app_lift_absorb vL TL ys t k
        (@inst_fun Y v T s (n - length ys + k) (m - length ys))).
      f_equal.
      rewrite (@sigma_lift_inst_fun_commute Y v T vL TL s (length ys) k
        (n - length ys + k) (m - length ys)) by lia.
      f_equal; lia.
    - rewrite (@sigma_bvar_simpl Y v T s (n + k) m) by lia.
      rewrite traverse_var.
      rewrite sigma_inst_fun_app by lia.
      destruct (nth_error ys (m - k)) eqn:?.
      + reflexivity.
      + apply nth_error_None in Heqo; lia.
  Qed.

  (* VarShift: (0, S) ~ I *)
  Lemma subst_VarShift:
    forall n i,
    i = 1 + n ->
    (* Nice generalization! *)
    subst_app [var n] (subst_lift i) ~ subst_lift n.
  Proof.
    admit.
  Admitted.

  (* ShiftCons: S o (y, s) ~ s *)
  Lemma subst_ShiftCons:
    forall i y ys s,
    i > 0 ->
    subst_comp (subst_lift i) (subst_app (y :: ys) s) ~
      subst_comp (subst_lift (i - 1)) (subst_app ys s).
  Proof.
    intros.
    apply subst_equiv_intro; intros v T vL TL k n Hkn; simpl.
    simplify decidable cases.
    do 2 rewrite traverse_var.
    simplify decidable cases.
    replace (i + n - k) with (S (i - 1 + n - k)) by lia.
    simpl.
    replace (i + n - S (length ys)) with (i - 1 + n - length ys) by lia.
    reflexivity.
  Qed.

  (* New rule! Generalizes ShiftCons... *)
  Lemma subst_ShiftApp:
    forall i ys s,
    i >= length ys ->
    subst_comp (subst_lift i) (subst_app ys s) ~
      subst_comp (subst_lift (i - length ys)) s.
  Proof.
    intros.
    apply subst_equiv_intro; intros v T vL TL k n Hkn; simpl.
    simplify decidable cases.
    do 2 rewrite traverse_var.
    simplify decidable cases.
    replace (nth_error ys (i + n - k)) with (@None Y) by
      (symmetry; apply nth_error_None; lia).
    f_equal; lia.
  Qed.

  (* IdL: I o s ~ s *)
  Lemma subst_IdL:
    forall s,
    subst_comp subst_ids s ~ s.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    rewrite sigma_inst_comp by auto.
    now rewrite sigma_ids_simpl by auto.
  Qed.

  (* IdR: s o I ~ s *)
  Lemma subst_IdR:
    forall s,
    subst_comp s subst_ids ~ s.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    rewrite sigma_inst_comp by auto.
    now rewrite sigma_ids_simpl by auto.
  Qed.

  (* AssEnv: (s o t) o u ~ s o (t o u) *)
  Lemma subst_AssEnv:
    forall s t u,
    subst_comp (subst_comp s t) u ~ subst_comp s (subst_comp t u).
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    now repeat rewrite sigma_inst_comp.
  Qed.

  (* MapEnv: (y, s) o t ~ (y[t], s o t) *)
  Lemma subst_MapEnv:
    forall ys s t,
    (* Note that we generalize this to the polyadic case! *)
    subst_comp (subst_app ys s) t ~ subst_app (smap t 0 ys) (subst_comp s t).
  Proof.
    admit.
  Admitted.

  (* SCons: (0[s], S o s) ~ s *)
  Lemma subst_SCons:
    forall s n m,
    m = 1 + n ->
    (* We want to simplify a drop! Notice k has to be 0 to avoid lifting. *)
    (* TODO: I believe this can be generalized... do we want it? *)
    subst_app [inst s (var n)] (subst_comp (subst_lift m) s) ~
      subst_comp (subst_lift n) s.
  Proof.
    admit.
  Admitted.

  (* ShiftLift1: S o U(s) ~ s o S, variants A and B *)
  Lemma subst_ShiftLift1A:
    forall i j s,
    i >= j ->
    subst_comp (subst_lift i) (subst_upn j s) ~
      subst_comp (subst_lift (i - j)) (subst_comp s (subst_lift j)).
  Proof.
    intros.
    apply subst_equiv_intro; intros v T vL TL k n Hkn; simpl.
    simplify decidable cases.
    do 2 rewrite traverse_var.
    simplify decidable cases.
    transitivity (@inst_fun Y v T s (j + k) (j + (i - j + n))).
    - f_equal; lia.
    - symmetry.
      apply (@sigma_lift_inst_fun_commute Y v T vL TL s j k k (i - j + n)); lia.
  Qed.

  Lemma subst_ShiftLift1B:
    forall i j s,
    i <= j ->
    subst_comp (subst_lift i) (subst_upn j s) ~
      subst_comp (subst_upn (j - i) s) (subst_lift i).
  Proof.
    intros.
    apply subst_equiv_intro; intros v T vL TL k n Hkn; simpl.
    simplify decidable cases.
    rewrite traverse_var.
    simplify decidable cases.
    transitivity (@inst_fun Y v T s (i + (j - i + k)) (i + n)).
    - f_equal; lia.
    - symmetry.
      apply (@sigma_lift_inst_fun_commute Y v T vL TL s i k (j - i + k) n); lia.
  Qed.

  (* ShiftLift2: S o (U(s) o t) ~ s o S o t, variants A and B *)
  Lemma subst_ShiftLift2A:
    forall i j s t,
    i >= j ->
    subst_comp (subst_lift i) (subst_comp (subst_upn j s) t) ~
      subst_comp (subst_lift (i - j)) (subst_comp s
        (subst_comp (subst_lift j) t)).
  Proof.
    intros.
    rewrite <- subst_AssEnv.
    rewrite subst_ShiftLift1A by lia.
    rewrite subst_AssEnv.
    rewrite subst_AssEnv.
    reflexivity.
  Qed.

  Lemma subst_ShiftLift2B:
    forall i j s t,
    i <= j ->
    subst_comp (subst_lift i) (subst_comp (subst_upn j s) t) ~
      subst_comp (subst_upn (j - i) s) (subst_comp (subst_lift i) t).
  Proof.
    intros.
    rewrite <- subst_AssEnv.
    rewrite subst_ShiftLift1B by lia.
    rewrite subst_AssEnv.
    reflexivity.
  Qed.

  (* Lift1: U(s) o U(t) ~ U(s o t), variants A and B *)
  Lemma subst_Lift1A:
    forall s t k j,
    k >= j ->
    subst_comp (subst_upn k s) (subst_upn j t) ~
      subst_upn j (subst_comp (subst_upn (k - j) s) t).
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    do 8 (try (rewrite sigma_inst_comp by auto);
          try (rewrite sigma_upn_simpl by auto)).
    replace (k0 + j + (k - j)) with (k0 + k) by lia.
    reflexivity.
  Qed.

  Lemma subst_Lift1B:
    forall s t k j,
    j >= k ->
    subst_comp (subst_upn k s) (subst_upn j t) ~
      subst_upn k (subst_comp s (subst_upn (j - k) t)).
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    do 8 (try (rewrite sigma_inst_comp by auto);
          try (rewrite sigma_upn_simpl by auto)).
    replace (k0 + k + (j - k)) with (k0 + j) by lia.
    reflexivity.
  Qed.

  (* Lift2: U(s) o (U(t) o u) ~ U(s o t) o u, variants A and B *)
  Lemma subst_Lift2A:
    forall s t u k j,
    k >= j ->
    subst_comp (subst_upn k s) (subst_comp (subst_upn j t) u) ~
      subst_comp (subst_upn j (subst_comp (subst_upn (k - j) s) t)) u.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    do 8 (try (rewrite sigma_inst_comp by auto);
          try (rewrite sigma_upn_simpl by auto)).
    replace (k0 + j + (k - j)) with (k0 + k) by lia.
    reflexivity.
  Qed.

  Lemma subst_Lift2B:
    forall s t u k j,
    j >= k ->
    subst_comp (subst_upn k s) (subst_comp (subst_upn j t) u) ~
      subst_comp (subst_upn k (subst_comp s (subst_upn (j - k) t))) u.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    do 8 (try (rewrite sigma_inst_comp by auto);
          try (rewrite sigma_upn_simpl by auto)).
    replace (k0 + k + (j - k)) with (k0 + j) by lia.
    reflexivity.
  Qed.

  (* LiftEnv: U(s) o (y, t) ~ (y, s o t) *)
  Lemma subst_LiftEnv:
    forall n s y ys t,
    n > 0 ->
    (* TODO: this can be generalized. Do we want it...? *)
    subst_comp (subst_upn n s) (subst_app (y :: ys) t) ~
      subst_app [y] (subst_comp (subst_upn (n - 1) s) (subst_app ys t)).
  Proof.
    intros.
    change (y :: ys) with ([y] ++ ys).
    rewrite <- sigma_app_app.
    rewrite sigma_lift_app by (simpl; lia).
    simpl length.
    reflexivity.
  Qed.

  (* New rule! Hmm... *)
  Lemma subst_LiftApp:
    forall n s ys t,
    n >= length ys ->
    subst_comp (subst_upn n s) (subst_app ys t) ~
      subst_app ys (subst_comp (subst_upn (n - length ys) s) t).
  Proof.
    now apply sigma_lift_app.
  Qed.

  (* New rule! Hmm... *)
  Lemma subst_LiftApp2:
    forall n s ys zs t,
    n >= length ys ->
    subst_comp (subst_upn n s) (subst_app (ys ++ zs) t) ~
      subst_app ys (subst_comp (subst_upn (n - length ys) s) (subst_app zs t)).
  Proof.
    intros.
    rewrite <- sigma_app_app.
    rewrite subst_LiftApp by lia.
    reflexivity.
  Qed.

  (* LiftId: U(I) ~ I *)
  Lemma subst_LiftId:
    forall i,
    subst_upn i subst_ids ~ subst_ids.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    rewrite sigma_upn_simpl by auto.
    now do 2 rewrite sigma_ids_simpl by auto.
  Qed.

  (* ShiftShift (additional!): S^i o S^j = S^(i + j) *)
  Lemma subst_ShiftShift:
    forall i j,
    subst_comp (subst_lift i) (subst_lift j) ~ subst_lift (i + j).
  Proof.
    intros.
    apply subst_equiv_intro; intros v T vL TL k n Hkn; simpl.
    simplify decidable cases.
    rewrite traverse_var.
    simplify decidable cases.
    f_equal; lia.
  Qed.

  (* LiftLift (additional!): U^i(U^j(s)) = U^(i+j)(s) *)
  Lemma subst_LiftLift:
    forall i j s,
    subst_upn i (subst_upn j s) ~ subst_upn (i + j) s.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    do 3 rewrite sigma_upn_simpl by auto.
    f_equal; lia.
  Qed.

  (* New rule! *)
  Lemma subst_AppNil:
    forall s,
    subst_app [] s ~ s.
  Proof.
    clear vY tYY tXY vYLaws tYYLaws tXYLaws; repeat intro.
    apply traverse_ext; intros l n.
    simpl.
    destruct (le_gt_dec (l + k) n).
    - rewrite Nat.sub_0_r.
      now destruct (n - (l + k)).
    - symmetry; apply sigma_bvar_simpl; lia.
  Qed.

  (* New rule! *)
  Lemma subst_AppApp:
    forall s xs ys,
    subst_app xs (subst_app ys s) ~ subst_app (xs ++ ys) s.
  Proof.
    now apply sigma_app_app.
  Qed.

  (* ---------------------------------------------------------------------- *)

  Lemma smap_length:
    forall s k xs,
    length (smap s k xs) = length xs.
  Proof.
    induction xs; simpl; congruence.
  Qed.

  Lemma smap_nil:
    forall s k,
    smap s k [] = [].
  Proof.
    auto.
  Qed.

  Lemma smap_cons:
    forall s k x xs,
    smap s k (x :: xs) = s k x :: smap s k xs.
  Proof.
    auto.
  Qed.

  Lemma smap_upn:
    forall xs s i k,
    smap (subst_upn i s) k xs = smap s (i + k) xs.
  Proof.
    induction xs; simpl; intros.
    - reflexivity.
    - rewrite IHxs; f_equal.
      rewrite sigma_upn_simpl by auto.
      f_equal; lia.
  Qed.

  Lemma bsmap_length:
    forall s k xs,
    length (bsmap s k xs) = length xs.
  Proof.
    induction xs; simpl; congruence.
  Qed.

  Lemma bsmap_nil:
    forall s k,
    bsmap s k [] = [].
  Proof.
    auto.
  Qed.

  Lemma bsmap_cons:
    forall s k x xs,
    bsmap s k (x :: xs) = s (length xs + k) x :: bsmap s k xs.
  Proof.
    intros; simpl.
    now rewrite bsmap_length.
  Qed.

  Lemma bsmap_upn:
    forall xs s i k,
    bsmap (subst_upn i s) k xs = bsmap s (i + k) xs.
  Proof.
    induction xs; simpl; intros.
    - reflexivity.
    - rewrite IHxs; f_equal.
      rewrite bsmap_length.
      rewrite sigma_upn_simpl by auto.
      f_equal; lia.
  Qed.

  (* ---------------------------------------------------------------------- *)

End Sigma.

(* *)

Global Opaque lift subst inst_rec inst smap bsmap.

(* *)

Arguments dbVarLaws Y {vY} {tXY}.
Arguments dbTraverseLaws X Y {vY} {tYY} {tXY}.

(* *)

Create HintDb sigma.

Ltac sigma_solver :=
  match goal with
  | |- dbVar _ =>
    typeclasses eauto
  | |- dbTraverse _ =>
    typeclasses eauto
  | |- @dbVarLaws _ _ _ =>
    typeclasses eauto
  | |- @dbTraverseLaws _ _ _ _ _ =>
    typeclasses eauto
  | |- ?G =>
    (* idtac "trying to solve" G; *)
    (* TODO: rewrite those if they are within the context of a substitution;
       this can most certainly be done by using proper setoid rewriting. *)
    try repeat (rewrite smap_length
         || rewrite bsmap_length
         || rewrite app_length
         || rewrite last_length
         || simpl length);
    lia
  end.

(* *)

Global Hint Rewrite sigma_lift_unfold using sigma_solver: sigma.
Global Hint Rewrite sigma_subst_unfold using sigma_solver: sigma.

(* Global Hint Rewrite subst_BVar using sigma_solver: sigma. *)
(* Global Hint Rewrite subst_LiftInst using sigma_solver: sigma. *)

Global Hint Rewrite subst_Inst using sigma_solver: sigma.
Global Hint Rewrite subst_Id using sigma_solver: sigma.
Global Hint Rewrite subst_FVarCons using sigma_solver: sigma.
Global Hint Rewrite subst_RVarCons using sigma_solver: sigma.
Global Hint Rewrite subst_VarApp using sigma_solver: sigma.
Global Hint Rewrite subst_VarShift1 using sigma_solver: sigma.
Global Hint Rewrite subst_VarShift2 using sigma_solver: sigma.
Global Hint Rewrite subst_FVarLift1 using sigma_solver: sigma.
Global Hint Rewrite subst_FVarLift2 using sigma_solver: sigma.
Global Hint Rewrite subst_RVarLift1 using sigma_solver: sigma.
Global Hint Rewrite subst_RVarLift2 using sigma_solver: sigma.
Global Hint Rewrite subst_Clos using sigma_solver: sigma.
(* -------------------------------------------------------------------------- *)
(* Global Hint Rewrite baz using sigma_solver: sigma. *)
(* -------------------------------------------------------------------------- *)

Global Hint Rewrite subst_ShiftZero using sigma_solver: sigma.
Global Hint Rewrite subst_LiftZero using sigma_solver: sigma.
Global Hint Rewrite subst_VarShift using sigma_solver: sigma.
Global Hint Rewrite subst_ShiftCons using sigma_solver: sigma.
Global Hint Rewrite subst_ShiftApp using sigma_solver: sigma.
Global Hint Rewrite subst_IdL using sigma_solver: sigma.
Global Hint Rewrite subst_IdR using sigma_solver: sigma.
Global Hint Rewrite subst_AssEnv using sigma_solver: sigma.
Global Hint Rewrite subst_MapEnv using sigma_solver: sigma.
Global Hint Rewrite subst_SCons using sigma_solver: sigma.
Global Hint Rewrite subst_ShiftLift1A using sigma_solver: sigma.
Global Hint Rewrite subst_ShiftLift1B using sigma_solver: sigma.
Global Hint Rewrite subst_ShiftLift2A using sigma_solver: sigma.
Global Hint Rewrite subst_ShiftLift2B using sigma_solver: sigma.
Global Hint Rewrite subst_Lift1A using sigma_solver: sigma.
Global Hint Rewrite subst_Lift1B using sigma_solver: sigma.
Global Hint Rewrite subst_Lift2A using sigma_solver: sigma.
Global Hint Rewrite subst_Lift2B using sigma_solver: sigma.
Global Hint Rewrite subst_LiftEnv using sigma_solver: sigma.
Global Hint Rewrite subst_LiftApp using sigma_solver: sigma.
Global Hint Rewrite subst_LiftApp2 using sigma_solver: sigma.
Global Hint Rewrite subst_LiftId using sigma_solver: sigma.
Global Hint Rewrite subst_ShiftShift using sigma_solver: sigma.
Global Hint Rewrite subst_LiftLift using sigma_solver: sigma.
Global Hint Rewrite subst_AppNil using sigma_solver: sigma.
Global Hint Rewrite subst_AppApp using sigma_solver: sigma.

(* TODO: rewrite those only within the context of a substitution! *)

Global Hint Rewrite smap_length using sigma_solver: sigma.
Global Hint Rewrite smap_nil using sigma_solver: sigma.
Global Hint Rewrite smap_cons using sigma_solver: sigma.
Global Hint Rewrite smap_upn using sigma_solver: sigma.
Global Hint Rewrite bsmap_length using sigma_solver: sigma.
Global Hint Rewrite bsmap_nil using sigma_solver: sigma.
Global Hint Rewrite bsmap_cons using sigma_solver: sigma.
Global Hint Rewrite bsmap_upn using sigma_solver: sigma.

(* TODO: figure out a way to restrict these rewritings. *)

Create HintDb sigma_cleanup.

Lemma minus_Sn_Sm:
  forall n m,
  S n - S m = n - m.
Proof.
  auto.
Qed.

Global Hint Rewrite Nat.sub_0_r: sigma_cleanup.
Global Hint Rewrite Nat.add_0_r: sigma_cleanup.
Global Hint Rewrite Nat.add_0_l: sigma_cleanup.
Global Hint Rewrite Nat.add_sub_assoc using lia: sigma_cleanup.
Global Hint Rewrite <- plus_n_Sm: sigma_cleanup.
Global Hint Rewrite plus_Sn_m: sigma_cleanup.
Global Hint Rewrite minus_Sn_Sm: sigma_cleanup.

(* *)

Ltac sigma :=
  (* TODO: is it possible to fold var in here...? *)
  (rewrite_strat topdown (hints sigma));
  (* TODO: we want to restrict the context in those... somehow... *)
  simpl length;
  (rewrite_strat try topdown (hints sigma_cleanup)).

(* -------------------------------------------------------------------------- *)

Section Tests.

  (* For now, we're not actually checking that the rewriting rules above are
     confluent and complete (although we indeed want them to be), as we need to
     expand them a bit from the definition of the sigma calculus. In order to
     make up for that, lets just check that the rewriting rules tactic is enough
     to validate the algebraic laws for both the sigma SP calculus, which was
     used by the autosubst library, and for the confluent sigma calculus. For
     reference, both calculi are described in the "Confluence Properties of Weak
     and Strong Calculi" paper. *)

  Variable X: Type.
  Variable Y: Type.

  Implicit Types x: X.
  Implicit Types y: Y.
  Implicit Types s t u v: @substitution Y.
  Implicit Types n m i k j l: nat.

  Context {vY: dbVar Y}.
  Context {tYY: dbTraverse Y Y}.
  Context {tXY: dbTraverse X Y}.
  Context {vYLaws: @dbVarLaws Y vY tYY}.
  Context {tYYLaws: @dbTraverseLaws Y Y vY tYY tYY}.
  Context {tXYLaws: @dbTraverseLaws X Y vY tXY tYY}.

  (* Lets first check the laws for the sigma SP calculus... we note that these
     differ a bit from the paper because they take non-zero indexes to be zero
     applied to the lifting substitution in there, i.e., n = 0[S^n]. *)

  Local Goal
    forall y s,
    (* FVarCons: 0[y, s] = y *)
    subst_cons y s 0 (var 0) = y.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall y s n,
    (* RVarCons: (1+n)[y, s] = n[s] *)
    subst_cons y s 0 (var (1 + n)) = s 0 (var n).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall n,
    (* VarShift1: n[S] = 1+n *)
    subst_lift 1 0 (var n) = var (1 + n).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall k x,
    (* Id: x[I] = x *)
    subst_ids k x = x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t x,
    (* Clos: x[s][t] = x[s o t] *)
    t 0 (s 0 x) = subst_comp s t 0 x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall k x,
    (* VarShift: (0, S) ~ I *)
    subst_cons (var 0) (subst_lift 1) k x = x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall y s k x,
    (* ShiftCons: S o (y, s) ~ s *)
    subst_comp (subst_lift 1) (subst_cons y s) k x = s k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s k x,
    (* IdL: I o s ~ s *)
    subst_comp subst_ids s k x = s k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s k x,
    (* IdR: s o I ~ s *)
    subst_comp s subst_ids k x = s k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t u k x,
    (* AssEnv: (s o t) o u ~ s o (t o u) *)
    subst_comp (subst_comp s t) u k x = subst_comp s (subst_comp t u) k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall y s t k x,
    (* MapEnv: (y, s) o t ~ (y[t], s o t) *)
    subst_comp (subst_cons y s) t k x = subst_cons (t 0 y) (subst_comp s t) k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s k x,
    (* SCons: (0[s], S o s) ~ s *)
    subst_cons (s 0 (var 0)) (subst_comp (subst_lift 1) s) k x = s k x.
  Proof.
    intros.
    now sigma.
  Qed.

  (* Now, lets check the additional laws for the confluent sigma calculus...
     notice that the confluent sigma calculus seems to drop the (VarShift) and
     the (SCons) rule, although we still want those because it allows us to
     equate more terms in the presence of metavariables. *)

  Local Goal
    forall s n,
    (* VarShift2: n[S o s] = (1+n)[s] *)
    subst_comp (subst_lift 1) s 0 (var n) = s 0 (var (1 + n)).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s,
    (* FVarLift1: 0[U(s)] = 0 *)
    subst_upn 1 s 0 (var 0) = var 0.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t,
    (* FVarLift2: 0[U(s) o t] = 0[t] *)
    subst_comp (subst_upn 1 s) t 0 (var 0) = t 0 (var 0).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s n,
    (* RVarLift1: (1+n)[U(s)] = n[s o S] *)
    subst_upn 1 s 0 (var (1 + n)) = subst_comp s (subst_lift 1) 0 (var n).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t n,
    (* RVarLift2: (1+n)[U(s) o t] = n[s o S o t] *)
    subst_comp (subst_upn 1 s) t 0 (var (1 + n)) =
      subst_comp s (subst_comp (subst_lift 1) t) 0 (var n).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s k x,
    (* ShiftLift1: S o U(s) ~ s o S *)
    subst_comp (subst_lift 1) (subst_upn 1 s) k x =
      subst_comp s (subst_lift 1) k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t k x,
    (* ShiftLift2: S o (U(s) o t) ~ s o S o t *)
    subst_comp (subst_lift 1) (subst_comp (subst_upn 1 s) t) k x =
      subst_comp s (subst_comp (subst_lift 1) t) k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t k x,
    (* Lift1: U(s) o U(t) ~ U(s o t) *)
    subst_comp (subst_upn 1 s) (subst_upn 1 t) k x =
      subst_upn 1 (subst_comp s t) k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t u k x,
    (* Lift2: U(s) o (U(t) o u) ~ U(s o t) o u *)
    subst_comp (subst_upn 1 s) (subst_comp (subst_upn 1 t) u) k x =
      subst_comp (subst_upn 1 (subst_comp s t)) u k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall s t y k x,
    (* LiftEnv: U(s) o (y, t) ~ (y, s o t) *)
    subst_comp (subst_upn 1 s) (subst_cons y t) k x =
      subst_cons y (subst_comp s t) k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall i k x,
    (* LiftId: U(I) ~ I *)
    subst_upn i subst_ids k x = subst_ids k x.
  Proof.
    intros.
    now sigma.
  Qed.

  (* We can also check some rules from the original de Bruijn implementation!
     These rules are used in the "Coq in Coq" paper I was originally following,
     but they can be found in older papers such as Huet's "Residual Theory in
     lambda-calculus". *)

  Local Ltac equal_modulo_arith :=
    reflexivity || assumption || lia || (progress f_equal; equal_modulo_arith).

  Local Hint Extern 0 => equal_modulo_arith: core.

  Local Goal
    (* Lifting by zero is a no-op. *)
    forall k x,
    lift 0 k x = x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    (* Instantiation and lifting commutation. *)
    forall x s i k j,
    k <= j ->
    lift i k (s j x) = s (i + j) (lift i k x).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    (* Instantiation and substitution commutation. *)
    forall x y i k j,
    k <= j ->
    lift i k (subst y j x) = subst y (i + j) (lift i k x).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    (* Lifting permutation. *)
    forall x i j k l,
    k <= l ->
    lift i k (lift j l x) = lift j (i + l) (lift i k x).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    (* Lifting simplification. *)
    forall x i j k l,
    k <= l + j ->
    l <= k ->
    lift i k (lift j l x) = lift (i + j) l x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    (* Simplification of substitution and lifting. *)
    forall x y i p k,
    p <= i + k ->
    k <= p ->
    subst y p (lift (1 + i) k x) = lift i k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall i x y p k,
    lift i (p + k) (subst y p x) = subst (lift i k y) p (lift i (1 + p + k) x).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall x y z p k,
    subst y (p + k) (subst z p x) =
      subst (subst y k z) p (subst y (1 + p + k) x).
  Proof.
    intros.
    now sigma.
  Qed.

  (* The following six rules appear in the s_e-calculus for confluence. *)

  Local Goal
    forall x y z i j,
    i <= j ->
    subst z j (subst y i x) =
      subst (subst z (j - i) y) i (subst z (1 + j) x).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall x y i j k,
    k < j ->
    j < k + i ->
    subst y j (lift i k x) = lift (i - 1) k x.
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall x y i j k,
    k + i <= j ->
    subst y j (lift i k x) = lift i k (subst y (j - i) x).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall x y i j k,
    j <= k + 1 ->
    (* Phi-sigma-transition... *)
    lift i k (subst y j x) = subst (lift i (k - j) y) j (lift i (1 + k) x).
  Proof.
    intros.
    sigma.
    f_equal.
    (* Oh no! *)
    destruct (le_lt_dec j k).
    - Fail sigma.
      admit.
    - Fail sigma.
      admit.
  Admitted.

  Local Goal
    forall x i j k l,
    l + j <= k ->
    lift i k (lift j l x) = lift j l (lift i (k - j) x).
  Proof.
    intros.
    now sigma.
  Qed.

  Local Goal
    forall x i j k l,
    l <= k ->
    k < l + j ->
    lift i k (lift j l x) = lift (j + i) l x.
  Proof.
    intros.
    now sigma.
  Qed.

  (* This rule appears in the simulation proof for the CBN CPS translation. *)
  Local Goal
    forall b n,
    subst (subst (var 1) n (var 0)) 0
      (lift (2 + n) 1 b) =
    subst (var 1) n (lift (2 + n) 1 b).
  Proof.
    intros.
    sigma.
    replace (S (S n)) with (2 + n) by auto.
    (* This is not yet proved by sigma. TODO: figure out why! Nevertheless, a
       simple check on n seems almost enough... *)
    destruct n.
    - now sigma.
    - admit.
  Admitted.

  (* An useful property. This is required by the machine semantics; luckly, we
     can solve it using sigma with a very simple case analysis. *)
  Local Goal
    forall s p k n,
    s (p + k) (var (p + n)) = lift p 0 (s k (var n)).
  Proof.
    intros.
    (* Another case like this appeared in the machine semantics file, at least
       in the code that I intend to remove. Could we generalize a tactic for
       these cases, i.e., do a sigma by cases? *)
    destruct (le_gt_dec k n).
    - now sigma.
    - now sigma.
  Qed.

  (* TODO: can we make right_cycle_right_cycle_simplification simpler? *)

  (* Oh no... *)

  Local Goal
    forall x xs k,
    bsmap (subst_cons (var 0) subst_ids) k
      (bsmap (subst_app [var 1; var 0] (subst_lift 2)) k
         (x :: xs)) =
    bsmap (subst_cons (var 0) subst_ids) (S k) (x :: xs).
  Proof.
    intros.
    Fail timeout 5 (rewrite_strat topdown (hints sigma)).
  Admitted.

End Tests.

(* -------------------------------------------------------------------------- *)
(* REFUTATIONS.                                                               *)
(*                                                                            *)
(* The four statements refuted below are FALSE.  The reason is always the      *)
(* same, and it is structural rather than arithmetical: the relation           *)
(* [subst_equiv] RE-QUANTIFIES the de Bruijn instances,                        *)
(*                                                                            *)
(*   Definition subst_equiv {Y} (s t: substitution): Prop :=                   *)
(*     forall X (vY: dbVar Y) (tXY: dbTraverse X Y) (tYY: dbTraverse Y Y),     *)
(*     ... -> forall k x, inst_rec s k x = inst_rec t k x.                     *)
(*                                                                            *)
(* while the two substitutions [s] and [t] it compares are fixed OUTSIDE that  *)
(* quantifier.  Hence any law whose statement embeds an element of [Y] that    *)
(* was built with the AMBIENT instance -- [var n], [inst s (var n)],           *)
(* [smap t 0 ys] -- silently claims that this element keeps behaving as a      *)
(* variable/substituted term under EVERY OTHER law-abiding instance of         *)
(* [dbVar Y] / [dbTraverse Y Y].  Nothing in [dbVarLaws] or [dbTraverseLaws]   *)
(* relates two different instances over the same carrier, so the claim fails.  *)
(*                                                                            *)
(* The witness is the pathological -- but perfectly lawful -- instance below,  *)
(* which reads variables through the involution swapping 0 and 1.  In general, *)
(* for ANY bijection [f] of [nat], [var := f] together with                    *)
(* [traverse g k x := g k (f^-1 x)] satisfies both law classes.                *)
(*                                                                            *)
(* Delete this whole block if the statements are ever fixed (the natural fix   *)
(* is to have [subst_equiv] range over the ambient [vY]/[tYY] instead of       *)
(* re-quantifying them).                                                       *)
(* -------------------------------------------------------------------------- *)

(* The 0 <-> 1 swap; it is its own inverse. *)

Local Definition sigma_sw (n: nat): nat :=
  match n with
  | 0 => 1
  | 1 => 0
  | S (S m) => S (S m)
  end.

Local Lemma sigma_sw_sw:
  forall n,
  sigma_sw (sigma_sw n) = n.
Proof.
  now destruct n as [ | [ | n ] ].
Qed.

(* A second, lawful de Bruijn structure over [nat], different from the         *)
(* canonical [nat_dbVar]/[nat_dbTraverse] pair.  These are plain definitions,  *)
(* NOT instances, so they do not interfere with typeclass resolution.          *)

Local Definition sigma_swVar: dbVar nat :=
  sigma_sw.

Local Definition sigma_swTraverse: dbTraverse nat nat :=
  fun f k n => f k (sigma_sw n).

Local Lemma sigma_swVarLaws:
  @dbVarLaws nat sigma_swVar sigma_swTraverse.
Proof.
  split; intros f k n.
  unfold traverse, sigma_swTraverse, var, sigma_swVar.
  now rewrite sigma_sw_sw.
Qed.

Local Lemma sigma_swTraverseLaws:
  @dbTraverseLaws nat nat sigma_swVar sigma_swTraverse sigma_swTraverse.
Proof.
  split; intros.
  (* traverse_ids *)
  - unfold traverse, sigma_swTraverse.
    rewrite H.
    unfold var, sigma_swVar.
    apply sigma_sw_sw.
  (* traverse_inj *)
  - specialize (H k (sigma_sw n)).
    unfold traverse, sigma_swTraverse in H.
    now rewrite sigma_sw_sw in H.
  (* traverse_ext *)
  - unfold traverse, sigma_swTraverse.
    apply (H 0).
  (* traverse_fun *)
  - unfold traverse, sigma_swTraverse.
    reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)

(* REFUTATION of [subst_VarShift] (see above; the ambient [var n] sitting      *)
(* inside the list is read back by a different instance's [traverse], which    *)
(* has no reason to treat it as the n-th variable).  The proposition below is  *)
(* the statement of [subst_VarShift] verbatim, with the Variables and Context  *)
(* of Section Sigma quantified explicitly at the front, and with the section   *)
(* notation "s ~ t" spelled out as its definition [@subst_equiv Y s t].        *)

Local Goal
  (forall (X: Type) (Y: Type)
          (vY: dbVar Y) (tYY: dbTraverse Y Y) (tXY: dbTraverse X Y)
          (vYLaws: @dbVarLaws Y vY tYY)
          (tYYLaws: @dbTraverseLaws Y Y vY tYY tYY)
          (tXYLaws: @dbTraverseLaws X Y vY tXY tYY),
   forall n i,
   i = 1 + n ->
   @subst_equiv Y (subst_app [@var Y vY n] (subst_lift i)) (subst_lift n))
  -> False.
Proof.
  intros H.
  assert (1 = 1 + 0) as He by lia.
  (* Instantiate the law at the canonical structure over [nat], with n := 0. *)
  specialize (H nat nat nat_dbVar nat_dbTraverse nat_dbTraverse
                nat_dbVarLaws nat_dbTraverseLaws nat_dbTraverseLaws 0 1 He).
  (* Now read the resulting equivalence at the swapped structure. *)
  specialize (H nat sigma_swVar sigma_swTraverse sigma_swTraverse
                sigma_swVarLaws sigma_swTraverseLaws sigma_swTraverseLaws 0 1).
  vm_compute in H.
  (* H : 0 = 1 *)
  discriminate.
Qed.

(* REFUTATION of [subst_MapEnv] (the list [smap t 0 ys] is computed with the   *)
(* ambient traversal, then re-read by the quantified one).  Statement verbatim,*)
(* with the section Variables/Context quantified at the front and "~" spelled  *)
(* out; [smap] is given its arguments explicitly (it is used at X := Y here).  *)

Local Goal
  (forall (X: Type) (Y: Type)
          (vY: dbVar Y) (tYY: dbTraverse Y Y) (tXY: dbTraverse X Y)
          (vYLaws: @dbVarLaws Y vY tYY)
          (tYYLaws: @dbTraverseLaws Y Y vY tYY tYY)
          (tXYLaws: @dbTraverseLaws X Y vY tXY tYY),
   forall (ys: list Y) (s t: @substitution Y),
   @subst_equiv Y (subst_comp (subst_app ys s) t)
     (subst_app (@smap Y Y vY tYY tYY t 0 ys) (subst_comp s t)))
  -> False.
Proof.
  intros H.
  specialize (H nat nat nat_dbVar nat_dbTraverse nat_dbTraverse
                nat_dbVarLaws nat_dbTraverseLaws nat_dbTraverseLaws
                [0] subst_ids (subst_lift 1)).
  specialize (H nat sigma_swVar sigma_swTraverse sigma_swTraverse
                sigma_swVarLaws sigma_swTraverseLaws sigma_swTraverseLaws 0 1).
  vm_compute in H.
  (* H : 2 = 1 *)
  discriminate.
Qed.

(* REFUTATION of [subst_SCons] (the head of the list, [inst s (var n)], is     *)
(* computed with the ambient structure).  Statement verbatim, with the section *)
(* Variables/Context quantified at the front, "~" spelled out, and [inst]      *)
(* given its arguments explicitly (it is used at X := Y here).                 *)

Local Goal
  (forall (X: Type) (Y: Type)
          (vY: dbVar Y) (tYY: dbTraverse Y Y) (tXY: dbTraverse X Y)
          (vYLaws: @dbVarLaws Y vY tYY)
          (tYYLaws: @dbTraverseLaws Y Y vY tYY tYY)
          (tXYLaws: @dbTraverseLaws X Y vY tXY tYY),
   forall (s: @substitution Y) n m,
   m = 1 + n ->
   @subst_equiv Y
     (subst_app [@inst Y Y vY tYY tYY s (@var Y vY n)]
        (subst_comp (subst_lift m) s))
     (subst_comp (subst_lift n) s))
  -> False.
Proof.
  intros H.
  assert (1 = 1 + 0) as He by lia.
  specialize (H nat nat nat_dbVar nat_dbTraverse nat_dbTraverse
                nat_dbVarLaws nat_dbTraverseLaws nat_dbTraverseLaws
                subst_ids 0 1 He).
  specialize (H nat sigma_swVar sigma_swTraverse sigma_swTraverse
                sigma_swVarLaws sigma_swTraverseLaws sigma_swTraverseLaws 0 1).
  vm_compute in H.
  (* H : 0 = 1 *)
  discriminate.
Qed.

(* REFUTATION of the anonymous "Phi-sigma-transition" [Local Goal] of Section  *)
(* Tests -- the one introduced by the comment "(* Phi-sigma-transition... *)", *)
(* declared at line 1727 and left [Admitted] at line 1742 of this file.  Note  *)
(* that this one has nothing to do with [subst_equiv]: it is simply false as   *)
(* stated, because the hypothesis [j <= k + 1] is one unit too weak.  The rule *)
(* does hold for [j <= k]; at [j = k + 1] the truncated subtraction [k - j]    *)
(* silently clamps to 0 and the two sides differ.  The witness below uses only *)
(* the canonical structure over [nat]: with i := 1, j := 1, k := 0 (so that    *)
(* [j <= k + 1] holds), x := 0 and y := 7, the left-hand side evaluates to 1   *)
(* and the right-hand side to 0.  Statement verbatim, with the section         *)
(* Variables/Context quantified at the front and [lift]/[subst] given their    *)
(* arguments explicitly (the inner [lift i (k - j) y] is used at X := Y).      *)

Local Goal
  (forall (X: Type) (Y: Type)
          (vY: dbVar Y) (tYY: dbTraverse Y Y) (tXY: dbTraverse X Y)
          (vYLaws: @dbVarLaws Y vY tYY)
          (tYYLaws: @dbTraverseLaws Y Y vY tYY tYY)
          (tXYLaws: @dbTraverseLaws X Y vY tXY tYY),
   forall (x: X) (y: Y) i j k,
   j <= k + 1 ->
   @lift X Y vY tXY i k (@subst X Y vY tXY tYY y j x) =
     @subst X Y vY tXY tYY (@lift Y Y vY tYY i (k - j) y) j
       (@lift X Y vY tXY i (1 + k) x))
  -> False.
Proof.
  intros H.
  assert (1 <= 0 + 1) as Hle by lia.
  specialize (H nat nat nat_dbVar nat_dbTraverse nat_dbTraverse
                nat_dbVarLaws nat_dbTraverseLaws nat_dbTraverseLaws
                0 7 1 1 0 Hle).
  vm_compute in H.
  (* H : 1 = 0 *)
  discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
