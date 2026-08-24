(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Equality.
Require Import Relations.
Require Import Morphisms.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Substitution.
Require Import Local.Constructions.Calculus.

(* Strong reduction! *)

Inductive step: env -> relation term :=
  (* Beta reduction. *)
  | step_beta:
    forall g t e f,
    step g (application (abstraction t e) f) (subst f 0 e)
  (* Zeta reduction. *)
  | step_zeta:
    forall g e t f,
    step g (definition e t f) (subst e 0 f)
  (* Delta reduction. *)
  | step_delta:
    forall g t e n,
    item (decl_def e t) g n ->
    step g (bound n) (lift (1 + n) 0 e)
  (* Pi reductions. *)
  | step_pi1:
    forall g e f t,
    step g (proj1 (pair e f t)) e
  | step_pi2:
    forall g e f t,
    step g (proj2 (pair e f t)) f
  (* Iota reductions. *)
  | step_tt:
    forall g t f1 f2,
    step g (bool_if bool_tt t f1 f2) f1
  | step_ff:
    forall g t f1 f2,
    step g (bool_if bool_ff t f1 f2) f2
  (* Congruence closure. *)
  | step_context:
    forall g e1 e2 h,
    step g e1 e2 ->
    step g (apply_context h e1) (apply_context h e2).

Global Hint Constructors step: cps.

Lemma declaration_existance_is_decidable:
  forall g n,
  { e | exists t, item (decl_def e t) g n } +
    { ~exists e t, item (decl_def e t) g n }.
Proof.
  induction g; intros.
  - right; intros (e, (t, ?)).
    inversion H.
  - destruct n.
    + clear IHg.
      destruct a.
      destruct o.
      * rename t0 into e.
        left.
        exists e, t.
        constructor.
      * right; intros (e, (u, ?)).
        inversion H.
    + destruct IHg with n.
      * left.
        destruct s as (e, ?H).
        exists e.
        destruct H as (t, ?H).
        exists t.
        constructor.
        assumption.
      * right; intros (e, (t, ?)).
        dependent destruction H.
        firstorder.
Qed.

(* TODO: move me! *)
Local Hint Extern 4 (~(_ = _)) => discriminate: cps.

Lemma abstraction_is_decidable:
  forall P: term -> Type,
  forall f1: (forall t e, P (abstraction t e)),
  forall f2: (forall x, (forall t e, x <> abstraction t e) -> P x),
  forall x,
  P x.
Proof.
  induction x; auto with cps.
Qed.

(* Lemma pair_is_decidable:
  forall P: term -> Type,
  forall f1: (forall t e f, P (pair t e f)),
  forall f2: (forall x, (forall t e f, x <> pair t e f) -> P x),
  forall x,
  P x.
Proof.
  induction x; auto with cps.
Qed. *)

(* Lemma bool_value_is_decidable:
  forall P: term -> Type,
  forall f1: P bool_tt,
  forall f2: P bool_ff,
  forall f3: (forall x, x <> bool_tt -> x <> bool_ff -> P x),
  forall x,
  P x.
Proof.
  induction x; auto with cps.
Qed. *)

(* An equivalent presentation of [step] in which the congruence rule above is
   broken down into one rule for each possible subterm position. This is useful
   because [step_context] is not directly invertible: the hole context makes it
   non-structural. *)

Inductive step_alt: env -> relation term :=
  | step_alt_beta:
    forall g t e f,
    step_alt g (application (abstraction t e) f) (subst f 0 e)
  | step_alt_zeta:
    forall g e t f,
    step_alt g (definition e t f) (subst e 0 f)
  | step_alt_delta:
    forall g t e n,
    item (decl_def e t) g n ->
    step_alt g (bound n) (lift (1 + n) 0 e)
  | step_alt_pi1:
    forall g e f t,
    step_alt g (proj1 (pair e f t)) e
  | step_alt_pi2:
    forall g e f t,
    step_alt g (proj2 (pair e f t)) f
  | step_alt_tt:
    forall g t f1 f2,
    step_alt g (bool_if bool_tt t f1 f2) f1
  | step_alt_ff:
    forall g t f1 f2,
    step_alt g (bool_if bool_ff t f1 f2) f2
  | step_alt_pi_type:
    forall g t1 t2 u,
    step_alt g t1 t2 ->
    step_alt g (pi t1 u) (pi t2 u)
  | step_alt_pi_body:
    forall g t u1 u2,
    step_alt g u1 u2 ->
    step_alt g (pi t u1) (pi t u2)
  | step_alt_abs_type:
    forall g t1 t2 e,
    step_alt g t1 t2 ->
    step_alt g (abstraction t1 e) (abstraction t2 e)
  | step_alt_abs_body:
    forall g t e1 e2,
    step_alt g e1 e2 ->
    step_alt g (abstraction t e1) (abstraction t e2)
  | step_alt_app_left:
    forall g e1 e2 f,
    step_alt g e1 e2 ->
    step_alt g (application e1 f) (application e2 f)
  | step_alt_app_right:
    forall g e f1 f2,
    step_alt g f1 f2 ->
    step_alt g (application e f1) (application e f2)
  | step_alt_def_val:
    forall g e1 e2 t f,
    step_alt g e1 e2 ->
    step_alt g (definition e1 t f) (definition e2 t f)
  | step_alt_def_type:
    forall g e t1 t2 f,
    step_alt g t1 t2 ->
    step_alt g (definition e t1 f) (definition e t2 f)
  | step_alt_def_body:
    forall g e t f1 f2,
    step_alt g f1 f2 ->
    step_alt g (definition e t f1) (definition e t f2)
  | step_alt_sigma_type:
    forall g t1 t2 u,
    step_alt g t1 t2 ->
    step_alt g (sigma t1 u) (sigma t2 u)
  | step_alt_sigma_body:
    forall g t u1 u2,
    step_alt g u1 u2 ->
    step_alt g (sigma t u1) (sigma t u2)
  | step_alt_pair_left:
    forall g e1 e2 f t,
    step_alt g e1 e2 ->
    step_alt g (pair e1 f t) (pair e2 f t)
  | step_alt_pair_right:
    forall g e f1 f2 t,
    step_alt g f1 f2 ->
    step_alt g (pair e f1 t) (pair e f2 t)
  | step_alt_pair_type:
    forall g e f t1 t2,
    step_alt g t1 t2 ->
    step_alt g (pair e f t1) (pair e f t2)
  | step_alt_proj1:
    forall g e1 e2,
    step_alt g e1 e2 ->
    step_alt g (proj1 e1) (proj1 e2)
  | step_alt_proj2:
    forall g e1 e2,
    step_alt g e1 e2 ->
    step_alt g (proj2 e1) (proj2 e2)
  | step_alt_if_term:
    forall g e1 e2 t f1 f2,
    step_alt g e1 e2 ->
    step_alt g (bool_if e1 t f1 f2) (bool_if e2 t f1 f2)
  | step_alt_if_type:
    forall g e t1 t2 f1 f2,
    step_alt g t1 t2 ->
    step_alt g (bool_if e t1 f1 f2) (bool_if e t2 f1 f2)
  | step_alt_if_then:
    forall g e t f1 f2 f3,
    step_alt g f1 f2 ->
    step_alt g (bool_if e t f1 f3) (bool_if e t f2 f3)
  | step_alt_if_else:
    forall g e t f1 f2 f3,
    step_alt g f2 f3 ->
    step_alt g (bool_if e t f1 f2) (bool_if e t f1 f3)
  | step_alt_thunk:
    forall g t1 t2,
    step_alt g t1 t2 ->
    step_alt g (thunk t1) (thunk t2)
  | step_alt_delay:
    forall g e1 e2,
    step_alt g e1 e2 ->
    step_alt g (delay e1) (delay e2)
  | step_alt_force:
    forall g e1 e2,
    step_alt g e1 e2 ->
    step_alt g (force e1) (force e2).

Local Hint Constructors step_alt: cps.

Lemma step_alt_context:
  forall g e1 e2,
  step_alt g e1 e2 ->
  forall h: context,
  step_alt g (h e1) (h e2).
Proof.
  intros until h.
  induction h; simpl; auto with cps.
Qed.

Local Hint Resolve step_alt_context: cps.

Lemma step_alt_complete:
  forall g e f,
  step g e f ->
  step_alt g e f.
Proof.
  induction 1; eauto with cps.
Qed.

Lemma step_alt_sound:
  forall g e f,
  step_alt g e f ->
  step g e f.
Proof.
  induction 1;
    first
      [ now constructor
      | now (eapply step_delta; eauto)
      | now apply (step_context _ _ _ (context_pi_type context_hole _))
      | now apply (step_context _ _ _ (context_pi_body _ context_hole))
      | now apply (step_context _ _ _ (context_abs_type context_hole _))
      | now apply (step_context _ _ _ (context_abs_body _ context_hole))
      | now apply (step_context _ _ _ (context_app_left context_hole _))
      | now apply (step_context _ _ _ (context_app_right _ context_hole))
      | now apply (step_context _ _ _ (context_def_val context_hole _ _))
      | now apply (step_context _ _ _ (context_def_type _ context_hole _))
      | now apply (step_context _ _ _ (context_def_body _ _ context_hole))
      | now apply (step_context _ _ _ (context_sigma_type context_hole _))
      | now apply (step_context _ _ _ (context_sigma_body _ context_hole))
      | now apply (step_context _ _ _ (context_pair_left context_hole _ _))
      | now apply (step_context _ _ _ (context_pair_right _ context_hole _))
      | now apply (step_context _ _ _ (context_pair_type _ _ context_hole))
      | now apply (step_context _ _ _ (context_proj1 context_hole))
      | now apply (step_context _ _ _ (context_proj2 context_hole))
      | now apply (step_context _ _ _ (context_if_term context_hole _ _ _))
      | now apply (step_context _ _ _ (context_if_type _ context_hole _ _))
      | now apply (step_context _ _ _ (context_if_then _ _ context_hole _))
      | now apply (step_context _ _ _ (context_if_else _ _ _ context_hole))
      | now apply (step_context _ _ _ (context_thunk context_hole))
      | now apply (step_context _ _ _ (context_delay context_hole))
      | now apply (step_context _ _ _ (context_force context_hole)) ].
Qed.


Lemma step_alt_is_decidable:
  forall e g,
  { f | step_alt g e f } + { forall f, ~step_alt g e f }.
Proof.
  induction e as
    [ s
    | n
    | t IHt u IHu
    | t IHt b IHb
    | b IHb c IHc
    | b IHb t IHt c IHc
    | t IHt u IHu
    | b IHb c IHc t IHt
    | b IHb
    | b IHb
    |
    |
    |
    | b IHb t IHt c1 IHc1 c2 IHc2
    | t IHt
    | b IHb
    | b IHb ]; intros g.
  (* Case: sort. *)
  - right; intros y Hy.
    inversion Hy.
  (* Case: bound. *)
  - destruct declaration_existance_is_decidable with g n as [ (b, ?H) | ?H ].
    + left; exists (lift (1 + n) 0 b).
      destruct H as (t, ?H).
      now apply step_alt_delta with t.
    + right; intros y Hy.
      inversion Hy; subst.
      firstorder.
  (* Case: pi. *)
  - destruct IHt with g as [ (x, ?H) | ?H ].
    + left; exists (pi x u); auto with cps.
    + destruct IHu with g as [ (x, ?H) | ?H ].
      * left; exists (pi t x); auto with cps.
      * right; intros y Hy.
        inversion Hy; subst; firstorder.
  (* Case: abstraction. *)
  - destruct IHt with g as [ (x, ?H) | ?H ].
    + left; exists (abstraction x b); auto with cps.
    + destruct IHb with g as [ (x, ?H) | ?H ].
      * left; exists (abstraction t x); auto with cps.
      * right; intros y Hy.
        inversion Hy; subst; firstorder.
  (* Case: application. *)
  - destruct IHb with g as [ (x, ?H) | ?H ].
    + left; exists (application x c); auto with cps.
    + destruct IHc with g as [ (x, ?H) | ?H ].
      * left; exists (application b x); auto with cps.
      * destruct b as [ | | | t1 b1 | | | | | | | | | | | | | ];
          try solve [ right; intros y Hy; inversion Hy; subst; firstorder ].
        left; exists (subst c 0 b1); auto with cps.
  (* Case: definition. *)
  - left; exists (subst b 0 c); auto with cps.
  (* Case: sigma. *)
  - destruct IHt with g as [ (x, ?H) | ?H ].
    + left; exists (sigma x u); auto with cps.
    + destruct IHu with g as [ (x, ?H) | ?H ].
      * left; exists (sigma t x); auto with cps.
      * right; intros y Hy.
        inversion Hy; subst; firstorder.
  (* Case: pair. *)
  - destruct IHb with g as [ (x, ?H) | ?H ].
    + left; exists (pair x c t); auto with cps.
    + destruct IHc with g as [ (x, ?H) | ?H ].
      * left; exists (pair b x t); auto with cps.
      * destruct IHt with g as [ (x, ?H) | ?H ].
        -- left; exists (pair b c x); auto with cps.
        -- right; intros y Hy.
           inversion Hy; subst; firstorder.
  (* Case: proj1. *)
  - destruct IHb with g as [ (x, ?H) | ?H ].
    + left; exists (proj1 x); auto with cps.
    + destruct b as [ | | | | | | | p q t1 | | | | | | | | | ];
        try solve [ right; intros y Hy; inversion Hy; subst; firstorder ].
      left; exists p; auto with cps.
  (* Case: proj2. *)
  - destruct IHb with g as [ (x, ?H) | ?H ].
    + left; exists (proj2 x); auto with cps.
    + destruct b as [ | | | | | | | p q t1 | | | | | | | | | ];
        try solve [ right; intros y Hy; inversion Hy; subst; firstorder ].
      left; exists q; auto with cps.
  (* Case: boolean. *)
  - right; intros y Hy.
    inversion Hy.
  (* Case: bool_tt. *)
  - right; intros y Hy.
    inversion Hy.
  (* Case: bool_ff. *)
  - right; intros y Hy.
    inversion Hy.
  (* Case: bool_if. *)
  - destruct IHb with g as [ (x, ?H) | ?H ].
    + left; exists (bool_if x t c1 c2); auto with cps.
    + destruct IHt with g as [ (x, ?H) | ?H ].
      * left; exists (bool_if b x c1 c2); auto with cps.
      * destruct IHc1 with g as [ (x, ?H) | ?H ].
        -- left; exists (bool_if b t x c2); auto with cps.
        -- destruct IHc2 with g as [ (x, ?H) | ?H ].
           ++ left; exists (bool_if b t c1 x); auto with cps.
           ++ destruct b as [ | | | | | | | | | | | | | | | | ];
                try solve [ right; intros y Hy; inversion Hy; subst;
                  firstorder ];
                [ left; exists c1; auto with cps
                | left; exists c2; auto with cps ].
  (* Case: thunk. *)
  - destruct IHt with g as [ (x, ?H) | ?H ].
    + left; exists (thunk x); auto with cps.
    + right; intros y Hy.
      inversion Hy; subst; firstorder.
  (* Case: delay. *)
  - destruct IHb with g as [ (x, ?H) | ?H ].
    + left; exists (delay x); auto with cps.
    + right; intros y Hy.
      inversion Hy; subst; firstorder.
  (* Case: force. *)
  - destruct IHb with g as [ (x, ?H) | ?H ].
    + left; exists (force x); auto with cps.
    + right; intros y Hy.
      inversion Hy; subst; firstorder.
Qed.


(* Pick a reduct for a term, in an arbitrary order (we prefer call-by-name).
   TODO: fix this! :( *)

Lemma step_is_decidable:
  forall g e,
  { f | step g e f } + { normal (step g) e }.
Proof with eauto with cps.
  intros.
  destruct step_alt_is_decidable with e g as [ (f, ?H) | ?H ].
  - left; exists f.
    now apply step_alt_sound.
  - right; intros y Hy.
    apply step_alt_complete in Hy.
    now apply H with y.
  (* intros.
  generalize dependent g.
  induction e; intros.
  (* Case: sort. *)
  - (* Sorts are atomics, of course. There's no step. *)
    right; repeat intro.
    dependent induction H.
    induction h; simpl in *; try easy...
  (* Case: bound. *)
  - (* A variable can reduce if and only if the environment defines it. *)
    destruct declaration_existance_is_decidable with g n as [ (e, ?H) | ?H ].
    + (* It does, so we have a delta reduction. *)
      left; eexists.
      destruct H as (t, ?H)...
    + (* There's no definition, so no reduction either. *)
      right; intros x ?.
      admit.
  (* Case: pi. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var e1 :: g) as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H1; firstorder.
  (* Case: abstraction. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var e1 :: g) as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H1; firstorder.
  (* Case: application. *)
  - (* In the standard reduction sequence, we reduce a redex as soon as it
       appears. So we'll check if we have a beta-redex right away. *)
    destruct e1 using abstraction_is_decidable...
    (* There's no beta-redex, check subterms. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with g as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H2.
    + subst; now apply H with t e.
    + firstorder.
    + firstorder.
  (* (* Case: definition. *)
  - (* Easy. This is always a zeta-redex! *)
    left...
  (* Case: sigma. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var e1 :: g) as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H1; firstorder.
  (* Case: pair. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with g as [ (x, ?H) | ?H ]...
    destruct IHe3 with g as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H2; firstorder.
  (* Case: proj1. *)
  - (* Do we have a pi-redex? *)
    destruct e using pair_is_decidable...
    (* Either our subterm has a redex, or we're in normal form. *)
    destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H1.
    + subst; now apply H with x f t.
    + firstorder.
  (* Case: proj2. *)
  - (* Exact same thing as the case for proj1 above. *)
    destruct e using pair_is_decidable...
    destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H1.
    + subst; rename e0 into e.
      now apply H with e x t.
    + firstorder.
  (* Case: boolean. *)
  - (* This is a const, so it's already in normal form. *)
    right; easy.
  (* Case: bool_tt. *)
  - (* Same as above. *)
    right; easy.
  (* Case: bool_ff. *)
  - (* Same as above too. *)
    right; easy.
  (* Case: bool_if. *)
  - (* We first check for the existence of an iota-redex in here... *)
    destruct e1 using bool_value_is_decidable...
    (* Check now for subterms... *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var boolean :: g) as [ (x, ?H) | ?H ]...
    destruct IHe3 with g as [ (x, ?H) | ?H ]...
    destruct IHe4 with g as [ (x, ?H) | ?H ]...
    (* The term is in normal form. *)
    right; intros x ?.
    inversion H5.
    + subst; contradiction.
    + subst; contradiction.
    + firstorder.
    + firstorder.
    + firstorder.
    + firstorder.
  (* Case: thunk. *)
  - destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H0.
    subst; rename e into t1.
    now apply H with t2.
  (* Case: delay. *)
  - destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H0.
    subst; rename e into e1.
    now apply H with e2.
  (* Case: force. *)
  - destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H0.
    subst; rename e into e1.
    now apply H with e2. *) *)
Qed.

Definition typing_equivalence: Type :=
  env -> relation term.

(* This relation is mentioned in Coq's documentation and in Bowman's papers.

   The documentation doesn't seem to suggest this is a congruence relation, but,
   according to Coq's [kernel/conversion.ml], it should be. In their conversion
   procedure they convert arrays of terms to their weak-head normal form and
   then compare the leftmost item; if it's a pi, a lambda, a constructor or etc,
   equal in both sides, they keep going (e.g., in an application). So, at this
   point, if only one side is a lambda, or only one side is a primitive record,
   they try to eta expand as described (symmetrically, indeed!). I believe that
   simply turning this relation into a congruence is enough to characterize this
   behavior, having the algorithm as a decision procedure, but then again we'd
   have to prove this. As we do not have arbitrary record types, we "specialize"
   the rules for the case of surjective pairing of sigma types. Remember that
   terms that are checked for convertibility by the typechecking algorithm are
   already expected to have the same type. *)

Inductive conv: typing_equivalence :=
  (* Common reduct. *)
  | conv_join:
    forall g e1 e2 f,
    rt(step g) e1 f ->
    rt(step g) e2 f ->
    conv g e1 e2
  (* Eta-expansion for lambda, abstraction on the left. *)
  | conv_eta_left:
    forall g e1 e2 t f1 f2,
    rt(step g) e1 (abstraction t f1) ->
    rt(step g) e2 f2 ->
    conv (decl_var t :: g) f1 (application (lift 1 0 f2) (bound 0)) ->
    conv g e1 e2
  (* Eta-expansion for lambda, abstraction on the right. *)
  | conv_eta_right:
    forall g e1 e2 t f1 f2,
    rt(step g) e1 f1 ->
    rt(step g) e2 (abstraction t f2) ->
    conv (decl_var t :: g) (application (lift 1 0 f1) (bound 0)) f2 ->
    conv g e1 e2
  (* Surjective pairing, pair on the left. *)
  | conv_sur_left:
    forall g e1 p q t e2 f,
    rt(step g) e1 (pair p q t) ->
    rt(step g) e2 f ->
    conv g p (proj1 f) ->
    conv g q (proj2 f) ->
    conv g e1 e2
  (* Surjective pairing, pair on the right. *)
  | conv_sur_right:
    forall g e1 p q t e2 f,
    rt(step g) e1 f ->
    rt(step g) e2 (pair p q t) ->
    conv g (proj1 f) p ->
    conv g (proj2 f) q ->
    conv g e1 e2
  (* TODO: eta for thunks... *)
  (* TODO: add congruence rules... *).

Global Hint Constructors conv: cps.

Lemma conv_refl:
  forall g,
  reflexive (conv g).
Proof.
  repeat intro.
  apply conv_join with x.
  - apply rt_refl.
  - apply rt_refl.
Qed.

Global Hint Resolve conv_refl: cps.

Lemma conv_sym:
  forall g,
  symmetric (conv g).
Proof.
  induction 1.
  - now apply conv_join with f.
  - eapply conv_eta_right; eauto with cps.
  - eapply conv_eta_left; eauto with cps.
  - eapply conv_sur_right; eauto with cps.
  - eapply conv_sur_left; eauto with cps.
Qed.

Global Hint Resolve conv_sym: cps.

(* If you're looking for the transitivity rule, conv_trans, that's into the
   [Constructions/Confluence.v] file, as it relies on confluence of course! *)

(* TODO: not true, since e and f may delta-reduce! *)
(* Lemma conv_context:
  forall (h: context) g e f,
  conv g e f ->
  conv g (h e) (h f).
Proof.
  admit.
Admitted. *)

(* Lemma surjective_pairing:
  forall g e t,
  conv g (pair (proj1 e) (proj2 e) t) e.
Proof.
  intros.
  eapply conv_sur_left.
  - apply rt_refl.
  - apply rt_refl.
  - apply conv_refl.
  - apply conv_refl.
Qed. *)

(* The lemma [conv_inst] below does NOT hold as stated: the relation [conv] is
   indexed by an environment [g], and delta reduction may unfold a variable
   which is defined in [g]; an arbitrary substitution, however, may replace such
   a variable by anything at all, while keeping [g] fixed. The lemmas below are
   used to build an explicit counterexample right after it. *)

Lemma step_bool_tt_absurd:
  forall g e,
  ~step g bool_tt e.
Proof.
  repeat intro.
  apply step_alt_complete in H.
  inversion H.
Qed.

Lemma step_bool_ff_absurd:
  forall g e,
  ~step g bool_ff e.
Proof.
  repeat intro.
  apply step_alt_complete in H.
  inversion H.
Qed.

Lemma rt_step_bool_tt:
  forall g f,
  rt(step g) bool_tt f ->
  f = bool_tt.
Proof.
  intros.
  apply clos_rt_rt1n in H.
  destruct H.
  - reflexivity.
  - exfalso.
    now apply step_bool_tt_absurd with g y.
Qed.

Lemma rt_step_bool_ff:
  forall g f,
  rt(step g) bool_ff f ->
  f = bool_ff.
Proof.
  intros.
  apply clos_rt_rt1n in H.
  destruct H.
  - reflexivity.
  - exfalso.
    now apply step_bool_ff_absurd with g y.
Qed.

Lemma conv_bool_ff_tt_absurd:
  forall g,
  ~conv g bool_ff bool_tt.
Proof.
  intros g ?.
  inversion H; subst;
    try (apply rt_step_bool_ff in H0);
    try (apply rt_step_bool_tt in H1);
    try discriminate;
    try congruence.
Qed.


Lemma conv_inst:
  forall g e f,
  conv g e f ->
  forall s,
  conv g (inst s e) (inst s f).
Proof.
  admit.
Admitted.

(* REFUTATION *)
Local Goal
  (forall g e f,
   conv g e f ->
   forall s,
   conv g (inst s e) (inst s f)) -> False.
Proof.
  intros H.
  (* In the environment below, the variable 0 is defined to be [bool_tt], so it
     is convertible to it by a delta reduction. *)
  assert (conv (decl_def bool_tt boolean :: nil) (bound 0) bool_tt) as H1.
  - apply conv_join with bool_tt.
    + apply rt_step.
      replace bool_tt with (lift (1 + 0) 0 bool_tt) at 2 by reflexivity.
      apply step_delta with boolean.
      constructor.
    + apply rt_refl.
  - (* Substituting [bool_ff] for the variable 0 breaks this, of course. *)
    specialize (H _ _ _ H1 (subst_cons bool_ff subst_ids)).
    assert (inst (subst_cons bool_ff subst_ids) (bound 0) = bool_ff) as E1 by
      reflexivity.
    assert (inst (subst_cons bool_ff subst_ids) bool_tt = bool_tt) as E2 by
      reflexivity.
    rewrite E1, E2 in H.
    now apply conv_bool_ff_tt_absurd in H.
Qed.

Check (conv_inst:
  forall g e f,
  conv g e f ->
  forall s,
  conv g (inst s e) (inst s f)).
