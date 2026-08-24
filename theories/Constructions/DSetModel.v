(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Program.
Require Import Equality.
Require Import Morphisms.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Substitution.
Require Import Local.Setoid.
Require Import Local.Category.
Require Import Local.Combinators.
Require Import Local.DSet.
Require Import Local.Universe.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Conversion.
Require Import Local.Constructions.TypeSystem.

Set Primitive Projections.

Definition dset_omega: Type :=
  dset (U uw) T.

(* TODO: might want to move this... *)

Import EqNotations.

Arguments finite_O {n}.
Arguments finite_S {n}.

Definition tt1 {l}: T (FINITE 1) :=
  rew <- [fun T => T] T_FINITE l 1 in finite_O.

Lemma FINITE_1_rect:
  forall l,
  forall P: T (@FINITE l 1) -> Type,
  P (@tt1 l) ->
  forall x: T (@FINITE l 1),
  P x.
Proof.
  intro.
  unfold tt1.
  rewrite T_FINITE; intros.
  compute in X.
  dependent destruction x.
  - assumption.
  - exfalso.
    inversion x.
Qed.

(* -------------------------------------------------------------------------- *)

Local Notation DSET := (dset (U uw) T).
Local Notation DMAP := (dmap (U uw) T).
Local Notation DFAM := (dset_family (U uw) T).

Program Definition dset_unit: DSET := {|
  dset_code := FINITE 1;
  dset_equiv := eq;
  dset_realization x y := True;
  dset_surjective y := I
|}.

(* Program Definition dset_pi (G: DSET) (D: DFAM G): DSET := {|

|}. *)

Program Definition dset_model: CwF := {|
  cwf_cat :=
    dset_category (U uw) T;
  cwf_empty := {|
    terminal := dset_unit;
    terminal_hom (X: DSET) := {|
      dmap_fun :=
        map (x: X) => tt1;
      dmap_machine := I
    |}
  |};
  cwf_ty (G: DSET) :=
    dset_family_setoid (U uw) T G;
  cwf_tsub (G: DSET) (D: DSET) :=
    (* T[S] := fun (d: D) => T (S d) *)
    map (S: DMAP D G) (T: DFAM G) =>
      existT (fun (d: D) => projT1 T (S d)) {|
        setoid_transport x y H :=
          setoid_transport (projT2 T) (cong S H)
      |};
  cwf_el (G: DSET) := {|
    setoid_family (T: dset_family (U uw) T G) :=
      _
  |}
  (* cwf_el (G: DSET) := {|
      setoid_family (T: dset_family (U uw) T G) :=
        dmap_setoid G T;
      setoid_family_prf := {|
        setoid_transport T U H := {|
          setoid_map E := {|
            dmap_fun (X: G) :=
              rew [dset_carrier C] H X in E X;
            dmap_wit := dmap_wit C E
          |}
        |}
      |}
    |} *)
|}.

Next Obligation of dset_model.
  repeat intro; simpl.
  trivial.
Qed.

Next Obligation of dset_model.
  repeat intro; simpl in *.
  (* Trying to destruct directly triggers a bug in Coq... *)
  assert (forall x, x = @tt1 uw).
  - clear; intros.
    destruct x using (@FINITE_1_rect uw).
    reflexivity.
  - apply H.
Qed.

Next Obligation of dset_model.
  apply (setoid_transport_irr _ _ (projT2 T)).
Qed.

Next Obligation of dset_model.
  apply (setoid_transport_id _ _ (projT2 T)).
Qed.

Next Obligation of dset_model.
  apply (setoid_transport_post _ _ (projT2 T)).
Qed.

Next Obligation of dset_model.
  admit.
Admitted.

Next Obligation of dset_model.
  admit.
Admitted.

Admit Obligations.

(*

Section DSetModel.

  Import EqNotations.

  (* These will be the telescopes! *)
  Variable C: SmallCategory.

  Program Definition dset_model: CwF := {|
    cwf_cat := dset_category C;
    cwf_empty := {|
      terminal := delta_unit C;
      terminal_hom X := {|
        dmap_fun x := ();
        dmap_wit := I
      |}
    |};
    cwf_ty := dset_family C;
    cwf_tsub (G D: dset C) :=
      map (S: dmap C D (const G)) (T: dset_family C G) =>
        fun (d: D) => T (S d);
    cwf_el (G: dset C) := {|
      setoid_family (T: dset_family C G) :=
        dmap_setoid C G T;
      setoid_family_prf := {|
        setoid_transport T U H := {|
          setoid_map E := {|
            dmap_fun (X: G) :=
              rew [dset_carrier C] H X in E X;
            dmap_wit := dmap_wit C E
          |}
        |}
      |}
    |};
    cwf_esub (G D: dset C) (T: dset_family C G) (S: dmap C D (const G)) :=
      map (E: dmap C G T) => {|
        dmap_fun (d: D) := E (S d);
        dmap_wit := B (dmap_wit C E) (dmap_wit C S)
      |};
    cwf_u (G: dset C) (n: nat) (g: G) :=
      delta_dset C;
    cwf_t (G: dset C) (n: nat) U :=
      dmap_fun C U;
    cwf_lift (G: dset C) n l (H: n < l) U :=
      U
  |}.

  Next Obligation of dset_model.
    repeat intro; simpl.
    now destruct (f x).
  Qed.

  Next Obligation of dset_model.
    repeat intro.
    now rewrite H.
  Qed.

  Next Obligation of dset_model.
    repeat intro.
    now rewrite H.
  Qed.

  Next Obligation of dset_model.
    destruct (H g); simpl.
    now apply dmap_preserves.
  Qed.

  Next Obligation of dset_model.
    repeat intro; simpl.
    destruct (H x0); simpl.
    apply H0.
  Qed.

  Next Obligation of dset_model.
    repeat intro; simpl.
    generalize (H2 x1) as Y.
    generalize (H1 x1) as X.
    clear H1 H2; intros.
    dependent destruction X; simpl.
    dependent destruction Y; simpl.
    reflexivity.
  Qed.

  Next Obligation of dset_model.
    repeat intro; simpl.
    generalize (H x1) as X; intros.
    dependent destruction X; simpl.
    reflexivity.
  Qed.

  Next Obligation of dset_model.
    repeat intro; simpl.
    generalize (H3 x1) as Z.
    generalize (H2 x1) as Y.
    generalize (H1 x1) as X.
    intros.
    dependent destruction X; simpl.
    dependent destruction Y; simpl.
    dependent destruction Z; simpl.
    reflexivity.
  Qed.

  Next Obligation of dset_model.
    apply dset_respectful with (dmap_wit C E (dmap_wit C S y)).
    - apply conv_B.
    - apply dmap_preserves.
      now apply (dmap_preserves C D (const G)).
  Qed.

  Next Obligation of dset_model.
    repeat intro; simpl.
    now rewrite H.
  Qed.

  Next Obligation of dset_model.
    repeat intro.
    reflexivity.
  Qed.

End DSetModel.

*)

(* -------------------------------------------------------------------------- *)

(* NOTE (independence of the two obligations left admitted above).

   The two obligations of [dset_model] that are left admitted above are the two
   congruence laws packed inside

     cwf_tsub {G D}: cwf_sub D G ~> cwf_ty G ~> cwf_ty D

   namely, writing [==] for the equality on types (which, in this model, is
   [dset_family_equiv]) and [A[S]] for the action of [cwf_tsub],

     (7)  A == B  ->  A[S] == B[S]        (S fixed, types related)
     (8)  S == R  ->  A[S] == A[R]        (type fixed, substitutions related)

   Now, [dset_family_equiv] is declared in [DSet.v] as a bare [Axiom]

     Axiom dset_family_equiv: forall G, dset_family G -> dset_family G -> Prop

   with the author's TODO right above it saying that the notion of equality on
   families still has to be defined.  The *only* constraints the development
   places on it are the three (themselves admitted, and likewise independent)
   obligations of [dset_family_setoid]: that [dset_family_equiv G] be an
   equivalence relation.  Since it is an [Axiom] and not a section variable, it
   cannot be instantiated, so neither obligation can be refuted inside Rocq; but
   neither can be proven either, and we machine-check this below by exhibiting
   two readings of the axiom, both of which satisfy every constraint the theory
   imposes on it (being an equivalence relation for each [G]), such that:

   - reading A ("all types are equal") validates both (7) and (8);
   - reading B ("types are equal when their underlying functions are equal, and
     everything is equal over a context whose code is [FINITE 1]") falsifies
     both (7) and (8).

   The correspondence is exact rather than approximate: (7) and (8) are stated
   below as [tsub_cong_ty E] and [tsub_cong_sub E], abstracted over the reading
   [E], and the two [Check]s further down confirm that

     dset_model_obligation_7: tsub_cong_ty (dset_family_equiv (U uw) T)
     dset_model_obligation_8: tsub_cong_sub (dset_family_equiv (U uw) T)

   i.e., that instantiating [E] with the axiom gives back, verbatim, the two
   obligations left admitted above.

   Two remarks on the reading of these results.

   First, an interpretation of the axiom has to be given for every [U] and [T],
   not just for [U uw] and [T]; the readings below only pin down the [U uw]/[T]
   instance, which is the only one [dset_model] uses, and one may take the total
   relation everywhere else, which keeps them equivalence relations.

   Second, [family_equiv_reading_B] does *not* depend on the admitted
   obligations (7) or (8) -- check it with [Print Assumptions]: it only uses
   [functional_extensionality_dep] and [Eqdep.Eq_rect_eq.eq_rect_eq], both from
   the standard library.  This is why [dfam_subst] below is spelled out rather
   than defined as [cwf_tsub dset_model]: the latter would drag the whole record
   [dset_model], hence every one of its admitted obligations, into the proof
   term.  It is nevertheless the very same operation, since it reuses the (fully
   proven) obligations 4, 5 and 6 of [dset_model]; that is exactly what makes
   the two [Check]s above go through.

   Reading B is the mathematically informative one: it shows that (7) and (8)
   are *not* mere bookkeeping.  (8) in particular forces [dset_family_equiv] to
   be coarse enough to identify two families that only agree up to the setoid
   equivalence of the base D-set; so whatever definition eventually replaces the
   axiom will have to be a genuinely "setoid-level" equality, and *not* the
   equality of the underlying functions.

   Everything below is an addition; none of it is used by anything above. *)

Import EqNotations.

(* Transport along an equality of types, and its inverse. *)

Lemma rew_rew_inv:
  forall (A B: Type) (e: A = B) (n: B),
  rew [fun X: Type => X] e in (rew <- [fun X: Type => X] e in n) = n.
Proof.
  intros A B e.
  destruct e; simpl.
  reflexivity.
Qed.

Local Definition natidx (d: T (@NAT uw)): nat :=
  rew [fun X: Type => X] (T_NAT uw) in d.

Local Definition natpt (n: nat): T (@NAT uw) :=
  rew <- [fun X: Type => X] (T_NAT uw) in n.

Lemma natidx_natpt:
  forall n,
  natidx (natpt n) = n.
Proof.
  intros n.
  apply rew_rew_inv.
Qed.

(* The codes [FINITE 1] and [NAT] are different, as the former denotes a
   singleton and the latter does not. *)

Lemma FINITE_1_neq_NAT:
  @FINITE uw 1 <> @NAT uw.
Proof.
  intro H.
  assert (Hs: forall a b: T (@NAT uw), a = b).
  - rewrite <- H.
    intros a b.
    destruct a using (@FINITE_1_rect uw).
    destruct b using (@FINITE_1_rect uw).
    reflexivity.
  - specialize (Hs (natpt 0) (natpt 1)).
    apply (f_equal natidx) in Hs.
    do 2 rewrite natidx_natpt in Hs.
    discriminate.
Qed.

(* A D-set on an arbitrary code, with the total equivalence and the total
   realization relation; everything about it is trivial. *)

Local Program Definition dset_triv (c: U uw): DSET := {|
  dset_code := c;
  dset_equiv x y := True;
  dset_realization x y := True;
  dset_surjective y := I
|}.

Lemma dset_triv_inj:
  forall c d,
  dset_triv c = dset_triv d -> c = d.
Proof.
  intros c d H.
  exact (f_equal dset_code H).
Qed.

(* The constant family, on an arbitrary D-set. *)

Local Program Definition dset_konst (G X: DSET): DFAM G :=
  existT (fun _: G => X) {| setoid_transport x y Heq := setoid_map_id |}.

Next Obligation of dset_konst.
  reflexivity.
Qed.

Next Obligation of dset_konst.
  reflexivity.
Qed.

Next Obligation of dset_konst.
  reflexivity.
Qed.

(* The action of [cwf_tsub] in [dset_model], i.e., type substitution; we give
   it a name so that we can talk about it below. *)

Local Definition dfam_subst {D G: DSET} (S: DMAP D G) (A: DFAM G): DFAM D :=
  existT (fun d: D => projT1 A (S d)) {|
    setoid_transport x y H := setoid_transport (projT2 A) (cong S H);
    setoid_transport_irr := dset_model_obligation_4 G D S A;
    setoid_transport_id := dset_model_obligation_5 G D S A;
    setoid_transport_post := dset_model_obligation_6 G D S A
  |}.

(* Two substitutions into [dset_triv NAT] which are equal as morphisms (the
   equivalence there is total) but which pick different points. *)

Local Program Definition dmap_pt (D: DSET) (n: nat):
  DMAP D (dset_triv (@NAT uw)) := {|
  dmap_fun := map (d: D) => natpt n;
  dmap_machine := I
|}.

Next Obligation of dmap_pt.
  repeat intro; simpl; trivial.
Qed.

Local Program Definition dmap_to_unit (D: DSET): DMAP D dset_unit := {|
  dmap_fun := map (d: D) => tt1;
  dmap_machine := I
|}.

Next Obligation of dmap_to_unit.
  repeat intro; simpl; trivial.
Qed.

(* A family over [dset_triv NAT] which is not constant: it takes two different
   values, distinguished by their codes. *)

Local Definition fam_code (n: nat): DSET :=
  match n with
  | 0 => dset_triv (@FINITE uw 1)
  | _ => dset_triv (@NAT uw)
  end.

Local Definition fam_point (n: nat): dset_carrier (U uw) T (fam_code n) :=
  match n as m return dset_carrier (U uw) T (fam_code m) with
  | 0 => tt1
  | _ => natpt 0
  end.

Local Definition famN (d: T (@NAT uw)): DSET :=
  fam_code (natidx d).

Local Definition famN_point (d: T (@NAT uw)):
  dset_carrier (U uw) T (famN d) :=
  fam_point (natidx d).

Lemma famN_trivial:
  forall d,
  forall x y: dset_carrier (U uw) T (famN d),
  dset_equiv (U uw) T (famN d) x y.
Proof.
  intros d.
  unfold famN, fam_code.
  destruct (natidx d); simpl; intros; trivial.
Qed.

Local Program Definition famNfamily: DFAM (dset_triv (@NAT uw)) :=
  existT famN {|
    setoid_transport a b H := map (z: famN a) => famN_point b
  |}.

Next Obligation of famNfamily.
  apply famN_trivial.
Qed.

Next Obligation of famNfamily.
  repeat intro.
  apply famN_trivial.
Qed.

Next Obligation of famNfamily.
  repeat intro.
  apply famN_trivial.
Qed.

Next Obligation of famNfamily.
  repeat intro.
  apply famN_trivial.
Qed.

(* The two obligations left admitted above, abstracted over the reading of the
   axiom [dset_family_equiv], together with the only constraint the development
   imposes on that axiom. *)

Local Definition family_equiv_is_equivalence
  (E: forall G: DSET, DFAM G -> DFAM G -> Prop): Prop :=
  (forall G (A: DFAM G), E G A A) /\
  (forall G (A B: DFAM G), E G A B -> E G B A) /\
  (forall G (A B C: DFAM G), E G A B -> E G B C -> E G A C).

Local Definition tsub_cong_ty
  (E: forall G: DSET, DFAM G -> DFAM G -> Prop): Prop :=
  forall (G D: DSET) (S: DMAP D G) (A B: DFAM G),
  E G A B -> E D (dfam_subst S A) (dfam_subst S B).

Local Definition tsub_cong_sub
  (E: forall G: DSET, DFAM G -> DFAM G -> Prop): Prop :=
  forall (G D: DSET) (S R: DMAP D G),
  dmap_equiv (U uw) T S R ->
  forall A: DFAM G,
  E D (dfam_subst S A) (dfam_subst R A).

(* These are, verbatim, the two obligations left admitted above. *)

Check (dset_model_obligation_7: tsub_cong_ty (dset_family_equiv (U uw) T)).
Check (dset_model_obligation_8: tsub_cong_sub (dset_family_equiv (U uw) T)).

(* Reading A: all types are equal.  This is an equivalence relation, and it
   validates both obligations. *)

Local Definition family_equiv_A: forall G: DSET, DFAM G -> DFAM G -> Prop :=
  fun G A B => True.

Lemma family_equiv_reading_A:
  family_equiv_is_equivalence family_equiv_A /\
  tsub_cong_ty family_equiv_A /\
  tsub_cong_sub family_equiv_A.
Proof.
  unfold family_equiv_is_equivalence, tsub_cong_ty, tsub_cong_sub,
    family_equiv_A.
  repeat split; intros; trivial.
Qed.

(* Reading B: two types are equal if their underlying functions are, or if the
   code of the context happens to be [FINITE 1].  This is an equivalence
   relation as well, but it falsifies both obligations. *)

Local Definition family_equiv_B: forall G: DSET, DFAM G -> DFAM G -> Prop :=
  fun G A B => projT1 A = projT1 B \/ dset_code G = @FINITE uw 1.

Lemma family_equiv_reading_B:
  family_equiv_is_equivalence family_equiv_B /\
  ~ tsub_cong_ty family_equiv_B /\
  ~ tsub_cong_sub family_equiv_B.
Proof.
  unfold family_equiv_is_equivalence, tsub_cong_ty, tsub_cong_sub,
    family_equiv_B.
  split; [| split ].
  (* [family_equiv_B] is an equivalence relation, so it satisfies every
     constraint that the development places on [dset_family_equiv]. *)
  - split; [| split ].
    + intros G A.
      left; reflexivity.
    + intros G A B [ ? | ? ].
      * left; symmetry; assumption.
      * right; assumption.
    + intros G A B C [ ? | ? ] [ ? | ? ].
      * left; congruence.
      * right; assumption.
      * right; assumption.
      * right; assumption.
  (* ...but it falsifies obligation (7). *)
  - intro H.
    assert (Hp: projT1 (dset_konst dset_unit (dset_triv (@FINITE uw 1)))
              = projT1 (dset_konst dset_unit (dset_triv (@NAT uw)))
              \/ dset_code dset_unit = @FINITE uw 1).
    + right; reflexivity.
    + specialize (H _ _ (dmap_to_unit (dset_triv (@NAT uw))) _ _ Hp).
      destruct H as [ H | H ].
      * apply (f_equal (fun f => f (natpt 0))) in H.
        unfold dfam_subst, dset_konst in H; simpl in H.
        apply dset_triv_inj in H.
        exact (FINITE_1_neq_NAT H).
      * apply FINITE_1_neq_NAT.
        symmetry.
        exact H.
  (* ...and it falsifies obligation (8) as well. *)
  - intro H.
    assert (Hp: dmap_equiv (U uw) T (dmap_pt (dset_triv (@NAT uw)) 0)
                           (dmap_pt (dset_triv (@NAT uw)) 1)).
    + unfold dmap_equiv; simpl; repeat intro; trivial.
    + specialize (H _ _ _ _ Hp famNfamily).
      destruct H as [ H | H ].
      * apply (f_equal (fun f => f (natpt 0))) in H.
        unfold dfam_subst, famNfamily, dmap_pt in H; simpl in H.
        unfold famN in H.
        do 2 rewrite natidx_natpt in H.
        simpl in H.
        apply dset_triv_inj in H.
        exact (FINITE_1_neq_NAT H).
      * apply FINITE_1_neq_NAT.
        symmetry.
        exact H.
Qed.
