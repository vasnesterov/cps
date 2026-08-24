(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import List.
Require Import Relations.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Conversion.
(* Require Import Local.Constructions.Confluence. *)

Import ListNotations.

Section Cumulativity.

  Variable R: typing_equivalence.

  (* As Luo defines it, the smallest partial order over terms with regard to
     conversion (here R) such that:
     - iset <= type 0 <= type 1 <= ...;
     - if U1 <= U2, Pi x: T.U1 <= Pi x: T.U2;   (pi types are covariant!)
     - if T1 <= T2 and U1 <= U2, Sigma x: T1.U1 <= Sigma x: T2.U2.

     TODO: please check that A <= A' and B <= B' implies A + B <= A' + B'...
     this means that we have to relax rules on branches of matches, we can check
     how the MetaCoq project does that! I do believe, though, that it should be
     admissible.

     TODO: I really wanna tweak this definition so that I do not allow reduction
     in it, separating the concerns... but still, this is the one given by Luo,
     Bowman, and Assaf (the latter on the "A calculus of Constructions with
     Explicit Subtyping" paper). *)

  Inductive cumul: env -> relation term :=
    | cumul_refl:
      forall g e1 e2,
      R g e1 e2 ->
      cumul g e1 e2
    | cumul_trans:
      forall g e1 e2 e3,
      cumul g e1 e2 ->
      cumul g e2 e3 ->
      cumul g e1 e3
    | cumul_iset:
      forall g n,
      cumul g iset (type n)
    | cumul_type:
      forall g n m,
      n < m ->
      cumul g (type n) (type m)
    | cumul_pi:
      forall g t u1 u2,
      cumul (decl_var t :: g) u1 u2 ->
      cumul g (pi t u1) (pi t u2)
    (* TODO: cumulativity for sigma, plus check coproducts. *).

  Hypothesis R_is_equiv: forall g, equivalence (R g).

  Lemma cumul_pi_inv:
    forall g t u1 u2,
    cumul g (pi t u1) (pi t u2) ->
    cumul (decl_var t :: g) u1 u2.
  Proof.
    intros.
    admit.
  Admitted.

  Lemma cumul_antisym:
    forall g e1 e2,
    cumul g e1 e2 ->
    cumul g e2 e1 ->
    R g e1 e2.
  Proof.
    induction 1; intros.
    - assumption.
    - apply equiv_trans with e2.
      + apply R_is_equiv.
      + apply IHcumul1.
        now apply cumul_trans with e3.
      + apply IHcumul2.
        now apply cumul_trans with e1.
    - (* Of course H can't happen. *)
      exfalso.
      admit.
    - (* Ditto! *)
      exfalso.
      admit.
    - apply cumul_pi_inv in H0.
      specialize (IHcumul H0).
      (* Now by congruence, great. *)
      admit.
  Admitted.

End Cumulativity.

(* -------------------------------------------------------------------------- *)
(* Both [cumul_pi_inv] and [cumul_antisym] above are FALSE AS STATED.

   The culprit is that they are stated for an ARBITRARY typing equivalence [R],
   subject only to [R] being an equivalence relation in every environment. Since
   [cumul_refl] injects [R] into [cumul], and [cumul_iset]/[cumul_type] allow one
   to strictly climb the universe hierarchy, an [R] which relates a pi type to a
   sort (respectively, which relates two different universes) breaks both. Both
   counterexamples below are kernels of a function, hence equivalences.        *)

(* Counterexample for [cumul_pi_inv]: an equivalence which identifies the pi
   type [pi boolean boolean] with [type 0], and [pi boolean bool_tt] with
   [type 1]. Then [pi boolean boolean <= pi boolean bool_tt] merely because
   [type 0 <= type 1], while [boolean] and [bool_tt] are unrelated. *)

Definition pi_inv_cex (e: term): term :=
  match e with
  | pi t u =>
    match t, u with
    | boolean, boolean => sort_term (type 0)
    | boolean, bool_tt => sort_term (type 1)
    | _, _ => pi t u
    end
  | _ => e
  end.

Definition Rpi: typing_equivalence :=
  fun g e1 e2 => pi_inv_cex e1 = pi_inv_cex e2.

Lemma Rpi_is_equiv:
  forall g,
  equivalence (Rpi g).
Proof.
  split; repeat intro; unfold Rpi in *; congruence.
Qed.

Lemma pi_inv_cex_pi_not_boolean:
  forall t u,
  pi_inv_cex (pi t u) <> boolean.
Proof.
  intros t u; simpl.
  destruct t; try discriminate.
  destruct u; discriminate.
Qed.

Lemma Rpi_cumul_boolean:
  forall g e1 e2,
  cumul Rpi g e1 e2 ->
  pi_inv_cex e1 = boolean ->
  pi_inv_cex e2 = boolean.
Proof.
  induction 1; intros Hb.
  - unfold Rpi in H; congruence.
  - auto.
  - simpl in Hb; discriminate.
  - simpl in Hb; discriminate.
  - now apply pi_inv_cex_pi_not_boolean in Hb.
Qed.

(* REFUTATION *)
Local Goal
  (forall R : typing_equivalence,
   (forall g : env, equivalence (R g)) ->
   forall (g : env) (t u1 u2 : term),
   cumul R g (pi t u1) (pi t u2) -> cumul R (decl_var t :: g) u1 u2) -> False.
Proof.
  intros H.
  assert (cumul Rpi nil (pi boolean boolean) (pi boolean bool_tt)) as H1.
  - apply cumul_trans with (sort_term (type 1)).
    + apply cumul_trans with (sort_term (type 0)).
      * apply cumul_refl; reflexivity.
      * apply cumul_type; lia.
    + apply cumul_refl; reflexivity.
  - specialize (H Rpi Rpi_is_equiv nil boolean boolean bool_tt H1).
    apply Rpi_cumul_boolean in H.
    + simpl in H; discriminate.
    + reflexivity.
Qed.

Check (cumul_pi_inv:
  forall R : typing_equivalence,
  (forall g : env, equivalence (R g)) ->
  forall (g : env) (t u1 u2 : term),
  cumul R g (pi t u1) (pi t u2) -> cumul R (decl_var t :: g) u1 u2).

(* Counterexample for [cumul_antisym]: an equivalence which identifies [type 2]
   with [type 0]. Then [type 0 <= type 1] and [type 1 <= type 2 = type 0], so
   the two universes are equivalent for [cumul], but they are not related by the
   equivalence relation itself. *)

Definition antisym_cex (e: term): term :=
  match e with
  | sort_term (type 2) => sort_term (type 0)
  | _ => e
  end.

Definition Ra: typing_equivalence :=
  fun g e1 e2 => antisym_cex e1 = antisym_cex e2.

Lemma Ra_is_equiv:
  forall g,
  equivalence (Ra g).
Proof.
  split; repeat intro; unfold Ra in *; congruence.
Qed.

(* REFUTATION *)
Local Goal
  (forall R : typing_equivalence,
   (forall g : env, equivalence (R g)) ->
   forall (g : env) (e1 e2 : term),
   cumul R g e1 e2 -> cumul R g e2 e1 -> R g e1 e2) -> False.
Proof.
  intros H.
  assert (Ra nil (sort_term (type 0)) (sort_term (type 1))) as H1.
  - apply H.
    + apply Ra_is_equiv.
    + apply cumul_type; lia.
    + apply cumul_trans with (sort_term (type 2)).
      * apply cumul_type; lia.
      * apply cumul_refl; reflexivity.
  - unfold Ra in H1; simpl in H1.
    discriminate.
Qed.

Check (cumul_antisym:
  forall R : typing_equivalence,
  (forall g : env, equivalence (R g)) ->
  forall (g : env) (e1 e2 : term),
  cumul R g e1 e2 -> cumul R g e2 e1 -> R g e1 e2).
