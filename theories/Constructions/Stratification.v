(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import List.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Substitution.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Conversion.
Require Import Local.Constructions.Cumulativity.
Require Import Local.Constructions.TypeSystem.
Require Import Local.Constructions.Inversion.

Import ListNotations.

(* Following "A New Extraction for Coq", we define a type scheme as something
   that necessarily becomes a type. For example, the term [Pi X: Type, X -> X]
   in Coq is a type scheme because it can't ever generate a term. On the other
   hand, [Pi X: Type, Pi x: X, x] is not a type scheme: it may generate a type,
   if applied, e.g., to [Prop], but it may generate a term, if applied, e.g.,
   to [nat]. Of course, this distinction happens because of cumulativity, since
   there are no unique types anymore (or, rather, a universe of types may have
   both large and small types).

   Independently if we use cumulativity or not, we may check that there's a
   syntactic way to check for type schemes: their types are typeable by arities,
   as they are called in the MetaCoq project and the "Coq Coq Correct!" paper.
   We do not assume here that arities are well-typed (though they must be!).

   TODO: this is quite conservative. Consider, for example, branching terms such
   as [if b then X else Y] where [X] and [Y] are arities themselves (e.g., Prop
   and Set). Coq will extract those as terms! *)

Inductive is_arity: term -> Prop :=
  | is_arity_now:
    forall s,
    is_arity (sort_term s)
  | is_arity_pi:
    forall t u,
    is_arity u ->
    is_arity (pi t u)
  (* Note that this constructor will not appear in normal forms. *)
  (* | is_arity_def:
    forall v t u,
    (* We take [u] instead of [u[v/x]] in here as MetaCoq does it. TODO: this
       doesn't seem to be what Coq is doing! Could it be that it's only checked
       in normal form...? *)
    is_arity u ->
    is_arity (definition v t u) *).

Inductive type_scheme (R: typing_equivalence) (g: env): term -> Prop :=
  | type_scheme_mk:
    forall e t,
    typing g e t R ->
    is_arity t ->
    type_scheme R g e.

(* Every sort is, trivially, a type scheme. *)

Lemma type_scheme_sort:
  forall R g s,
  valid_env g R ->
  type_scheme R g (sort_term s).
Proof.
  intros.
  destruct s.
  - apply type_scheme_mk with (type 0).
    + now repeat constructor.
    + constructor.
  - apply type_scheme_mk with (type (1 + n)).
    + now repeat constructor.
    + constructor.
Qed.

(* Local Goal
  forall R,
  type_scheme R [] polymorphic_id_type.
Proof.
  intros.
  apply type_scheme_mk with (sort iset).
  - repeat econstructor.
    + now vm_compute.
    + now vm_compute.
    + now vm_compute.
    + now vm_compute.
  - constructor.
Qed.

Local Goal
  forall R,
  ~type_scheme R [] polymorphic_id_term.
Proof.
  repeat intro.
  dependent destruction H.
  (* We need a few inversion lemmas... *)
  admit.
Admitted. *)

Lemma is_arity_is_dec:
  forall t,
  { is_arity t } + { ~is_arity t }.
Proof.
  induction t; try (right; now inversion 1).
  - left; constructor.
  - destruct IHt2.
    + left; now constructor.
    + right; now inversion 1.
Qed.

Definition schemes_only (R: typing_equivalence) (g: env): Prop :=
  forall d n,
  (* TODO: improve this definition... *)
  item d g n ->
  exists s: sort, typing g (lift (S n) 0 (snd d)) (sort_term s) R.

Definition well_sorted (R: typing_equivalence) (g: env) (t: term): Prop :=
  schemes_only R g /\ type_scheme R g t.

Theorem sorting:
  forall R j,
  infer R j ->
  match j with
  (* TODO: review subst here... *)
  | valid_env g => schemes_only R g
  | valid_subst _ _ _ => True
  | typing g e t => well_sorted R g t
  end.
Proof.
  induction 1; intros.
  (* Case: iset. *)
  - split; auto.
    exists (type 1).
    + now constructor.
    + constructor.
  (* Case: type. *)
  - split; auto.
    exists (type (2 + n)).
    + now constructor.
    + constructor.
  (* Case: var. *)
  - subst; split; auto.
    destruct IHinfer with (@None term, t) n as (s, ?).
    + assumption.
    + econstructor.
      * eassumption.
      * constructor.
  (* Case: ref. *)
  - subst; split; auto.
    destruct IHinfer with (Some e, t) n as (s, ?).
    + assumption.
    + econstructor.
      * eassumption.
      * constructor.
  (* Case: pi_type. *)
  - assumption.
  (* Case: pi_iset. *)
  - destruct IHinfer1.
    destruct IHinfer2.
    split; auto.
    apply type_scheme_sort.
    now apply valid_env_typing in H.
  (* Case: abstraction. *)
  - destruct IHinfer as (?H, ?H).
    split.
    + admit.
    + admit.
  (* Case: application. *)
  - (* TODO: Type schemes are stable under substitution according to "A New
       Extraction for Coq". *)
    subst.
    admit.
  (* Case: definition. *)
  - (* Ditto. *)
    admit.
  (* Case: sigma. *)
  - admit.
  (* Case: pair. *)
  - admit.
  (* Case: projection 1. *)
  - admit.
  (* Case: projection 2. *)
  - admit.
  (* Case: bool. *)
  - admit.
  (* Case: true. *)
  - admit.
  (* Case: false. *)
  - admit.
  (* Case: if. *)
  - admit.
  (* Case: conv. *)
  - admit.
  (* Case: empty env. *)
  - repeat intro.
    exfalso.
    inversion H.
  (* Case: env var. *)
  - repeat intro.
    dependent destruction H0; simpl.
    + exists s.
      change (sort_term s) with (lift 1 0 (sort_term s)).
      apply weakening.
      * assumption.
      * now apply valid_env_var with s.
    + destruct IHinfer.
      specialize (H1 d n H0) as (s2, ?).
      exists s2.
      change (sort_term s2) with (lift 1 0 (sort_term s2)).
      replace (lift (S (S n)) 0 (snd d)) with (lift 1 0 (lift (S n) 0 (snd d)))
        by now sigma.
      apply weakening.
      * assumption.
      * now apply valid_env_var with s.
  (* Case: env def. *)
  - intros d n ?.
    destruct n.
    + dependent destruction H1; simpl.
      exists s.
      change (sort_term s) with (lift 1 0 (sort_term s)).
      apply weakening.
      * assumption.
      * now apply valid_env_def with s.
    + dependent destruction H1.
      destruct IHinfer1.
      specialize (H2 d n H1) as (s2, ?).
      exists s2.
      change (sort_term s2) with (lift 1 0 (sort_term s2)).
      replace (lift (S (S n)) 0 (snd d)) with (lift 1 0 (lift (S n) 0 (snd d)))
        by now sigma.
      apply weakening.
      * assumption.
      * now apply valid_env_def with s.
  (* Case: id substitution. *)
  - trivial.
  (* Case: lift substitution. *)
  - trivial.
  (* Case: comp substitution. *)
  - trivial.
  (* Case: cons substitution. *)
  - trivial.
Admitted.

(* -------------------------------------------------------------------------- *)
(* The theorem [sorting] above is FALSE AS STATED.

   The culprit is the (PAIR) rule of the type system: it concludes that the term
   [pair e f (sigma t u)] has type [sigma t u] from [G |- e: t] and from
   [G |- f: u[e/x]] alone, without ever requiring that [Sigma x: t.u] itself be
   well formed. Since the only rules which may assign a type to [sigma t u] are
   (SIGMA), which does require [G, x: t |- u: s], and (CONV), which needs a
   previous typing derivation for [sigma t u], it follows that we may build a
   term whose type is a sigma type which is not typeable at all, and thus is not
   a type scheme.

   Note, further, that [typing_equivalence] is merely [env -> relation term], so
   the relation [R] is completely arbitrary: it need not be a congruence, an
   equivalence, or even stable under any environment change. We exploit that by
   picking an [R] which is nonempty in the empty environment only. *)

Definition bad_R: typing_equivalence :=
  fun g e1 e2 =>
    g = [] /\
    ((e1 = pi boolean boolean /\ e2 = sort_term iset) \/
     (e1 = boolean /\ e2 = abstraction boolean bool_tt)).

(* In a nonempty environment, [bad_R] is empty, so cumulativity may only relate
   a pi type to another pi type in there. *)

Lemma bad_R_cumul_pi:
  forall g x y,
  cumul bad_R g x y ->
  g <> [] ->
  forall t u,
  x = pi t u ->
  exists t' u', y = pi t' u'.
Proof.
  induction 1; intros.
  - destruct H as (?, _).
    contradiction.
  - destruct (IHcumul1 H1 t u H2) as (t1, (u1, ?)).
    exact (IHcumul2 H1 t1 u1 H3).
  - discriminate.
  - discriminate.
  - clear H1.
    now exists t, u2.
Qed.

(* Thus, in the environment [x: Pi b: bool.bool], the variable [x] can only be
   assigned pi types, and in particular it may never be assigned a sort. *)

Lemma bad_R_bound:
  forall x,
  typing [decl_var (pi boolean boolean)] (bound 0) x bad_R ->
  exists t u, x = pi t u.
Proof.
  intros.
  dependent induction H.
  - clear IHinfer.
    dependent destruction H0.
    now exists boolean, boolean.
  - clear IHinfer.
    dependent destruction H0.
  - clear IHinfer2.
    destruct (IHinfer1 t eq_refl eq_refl) as (t1, (u1, ?)).
    apply bad_R_cumul_pi with (g := [decl_var (pi boolean boolean)])
      (x := t) (t := t1) (u := u1).
    + exact H1.
    + intro; discriminate.
    + assumption.
Qed.

(* And therefore the sigma type below is not typeable. *)

Lemma bad_R_sigma:
  forall x,
  ~typing [] (sigma (pi boolean boolean) (bound 0)) x bad_R.
Proof.
  intros x ?.
  dependent induction H.
  - clear IHinfer1 IHinfer2.
    apply bad_R_bound in H0 as (t1, (u1, ?)).
    discriminate.
  - clear IHinfer2.
    exact (IHinfer1 t eq_refl eq_refl).
Qed.

(* REFUTATION *)
Local Goal
  (forall R j,
   infer R j ->
   match j with
   | valid_env g => schemes_only R g
   | valid_subst _ _ _ => True
   | typing g e t => well_sorted R g t
   end) -> False.
Proof.
  intros H.
  (* First, some easy derivations. *)
  assert (valid_env [] bad_R) as H1 by constructor.
  assert (typing [] boolean iset bad_R) as H2 by now constructor.
  assert (valid_env [decl_var boolean] bad_R) as H3 by
    now apply valid_env_var with iset.
  assert (typing [decl_var boolean] boolean iset bad_R) as H4 by now constructor.
  assert (typing [] (pi boolean boolean) iset bad_R) as H5 by
    now apply typing_pi_iset with iset.
  assert (typing [] (abstraction boolean bool_tt) (pi boolean boolean) bad_R)
    as H6 by (apply typing_abs; now constructor).
  (* The lambda abstraction is, by [bad_R], convertible to a sort. *)
  assert (typing [] (abstraction boolean bool_tt) (sort_term iset) bad_R)
    as H7.
  - apply typing_conv with (pi boolean boolean) (type 0).
    + assumption.
    + now constructor.
    + apply cumul_refl.
      repeat split.
      now left.
  - (* And thus [tt] may be given the lambda abstraction as its type. *)
    assert (typing [] bool_tt (abstraction boolean bool_tt) bad_R) as H8.
    + apply typing_conv with boolean iset.
      * now constructor.
      * assumption.
      * apply cumul_refl.
        repeat split.
        right; now split.
    + (* Now we may build a pair whose type is the bogus sigma type. *)
      assert (typing []
        (pair (abstraction boolean bool_tt) bool_tt
          (sigma (pi boolean boolean) (bound 0)))
        (sigma (pi boolean boolean) (bound 0)) bad_R) as H9.
      * apply typing_pair.
        --- assumption.
        --- exact H8.
      * (* Which contradicts the theorem. *)
        apply H in H9 as (_, ?).
        dependent destruction H0.
        now apply bad_R_sigma in H0.
Qed.

Check (sorting:
  forall R j,
  infer R j ->
  match j with
  | valid_env g => schemes_only R g
  | valid_subst _ _ _ => True
  | typing g e t => well_sorted R g t
  end).


Corollary validity:
  forall R g e t,
  typing g e t R ->
  type_scheme R g t.
Proof.
  intros.
  now apply sorting in H as (?H, ?H).
Qed.

(* Validity says that if [G |- e : t], then [t] is a type scheme, thus there is
   some arity [a] such that [G |- t : a]. As arities are products, this means
   that there is an [s] such [G |- a : s]... how can we decide what receives or
   not negations during the translation, specially if we allow comulativity?

   IDEA: can we "fix" this by not caring...? E.g., could we, instead of using a
   type such as [~(x: T, ~U)], simply use [Pi x: T.U]? Then we really don't have
   to translate anything... *)

(* ---------------------------------------------------------------------------*)

(* TODO: rewrite this.

   We follow the usual definition of syntactic classes for terms, types and
   kinds in the calculus of constructions. These syntactic classes give us an
   equivalent formulation of the syntax which is guaranteed by typing, as we
   shall verify. Most interestingly, terms can't be type schemes, but types and
   kinds need to be, which is quite convenient. We will promptly ignore the
   distinction between type variables and term variables. TODO: do we want the
   classification to live in Prop...? *)

Variant class: Set :=
  | class_arity
  | class_type_scheme
  | class_term.

Local Notation KIND := class_arity.
Local Notation TYPE := class_type_scheme.
Local Notation TERM := class_term.

(*
  ...
*)

Inductive stratify: class -> list class -> term -> Prop :=
  | stratify_universe:
    forall h u,
    stratify KIND h (sort_term u)
  (* --------------------------- *)
  | stratify_type_variable:
    forall h n,
    item KIND h n ->
    stratify TYPE h (bound n)
  (* --------------------------- *)
  | stratify_term_variable:
    forall h n,
    item TYPE h n ->
    stratify TERM h (bound n).

Global Coercion stratify: class >-> Funclass.

Lemma syntactic_class_is_unique:
  forall c1 g e,
  stratify c1 g e ->
  forall c2,
  stratify c2 g e ->
  c1 = c2.
Proof.
  induction 1; intros.
  - dependent destruction H.
    reflexivity.
  - dependent destruction H0.
    + reflexivity.
    + exfalso.
      enough (TYPE = KIND) by discriminate.
      now apply item_unique with h n.
  - dependent destruction H0.
    + exfalso.
      enough (TYPE = KIND) by discriminate.
      now apply item_unique with h n.
    + reflexivity.
Qed.

Inductive stratified_env: env -> list class -> Prop :=
  | stratified_env_nil:
    stratified_env [] []
  | stratified_env_cons:
    forall d t c g h,
    stratified_env g h ->
    stratify c h t ->
    stratified_env ((d, t) :: g) (c :: h).
