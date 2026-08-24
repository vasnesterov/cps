(******************************************************************************)
(*   Copyright (c) 2019--2025 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import List.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Syntax.
Require Import Local.Context.
Require Import Local.Intuitionistic.
Require Local.Constructions.

Import ListNotations.

Module TT := Local.Constructions.

(* Let's start with CBV; after that, lets split the file in two, of course. *)

(*

  Some musings (TODO: rewrite or move later)...

  Consider a source term:

    |-
      (let f: (forall T: Type, T -> T) :=
         fun (T: Type) (x: T) =>
           x
       in fun (x: f Set bool) =>
         f bool x) : bool -> bool

  How should this be CPS-translated? We notice we're using f both in type-level
  and in term-level! It's CBV translation (as CBV is the standard one) would be
  as follows:

      k: ~~(bool, ~bool)
    |-k
      k<f>
      { f<T: Type, k: ~~(x: T, ~T)> =
        k<v>
        { v<x: T, k: ~T> =
          k<x>
        }
      }
      { k<f: ~(T: Type, k: ~~(x: T, k: ~T))> =
        k<v>
        { v<x: El(f Set bool), k: ~El(f Set bool)> =
          [f nat x]
        }
      }

  TODO: elaborate on the above! Prove it if possible.
*)

(* -------------------------------------------------------------------------- *)

(*
  The dependent CPS language makes a more strict distinction between commands,
  type schemes and arities than the calculus of constructions does. Also, as we
  wish to use negation for small types rather than (as Kennedy does) interpret
  arrow types, we use codes and an interpretation function (à la Tarski). Codes
  may be erased at runtime if so desired, but they could carry information to
  allow for type cases such as done in Idris.

  We start with the a simple CPS translation, unoptimized, based on Plotkin's
  CBV translation, extending it as required with thunks and coproducts.
*)

Local Notation R := TT.conv.

Local Coercion TT.lift_judgement: TT.typing_judgement >-> Funclass.

Definition RET (k: nat) (x: nat): pseudoterm :=
  jump (bound k) [bound x].

Definition LET (h: context) (b: pseudoterm): pseudoterm :=
  h b.

Definition FUN (ts: list pseudoterm) (c: pseudoterm): context :=
  context_left context_hole ts c.

Definition BIND (b: pseudoterm) ts (c: pseudoterm): pseudoterm :=
  bind b ts c.

Definition CALL (f: nat) (x: nat) (k: nat): pseudoterm :=
  jump (bound f) [bound x; bound k].

(* TODO: check requirements for constructors, please. *)

Axiom PLACEHOLDER: TT.decl.

Local Notation VAR n :=
  (RET 0 (1 + n)).

Local Notation ABS b t1 t2 :=
  (LET (FUN [t1; t2] b) (RET 1 0)).

Local Notation APP b c t1 t2 :=
  (BIND b [t1] (BIND c [t2] (CALL 1 2 0))).

Inductive dcps: TT.env -> TT.term -> pseudoterm -> Prop :=
  (*
    [G |- x] = k<x>

             = RETURN x TO k
  *)
  | dcps_return:
    forall g n t,
    TT.typing g (TT.bound n) t R ->
    ~TT.type_scheme R g (TT.bound n) ->
    dcps g (TT.bound n) (VAR n)
  (*
    [G |- \x: T.e] = k<v> { v<x: [T], k: ~[U]> = [e] }

                   = LET
                       v = FUN[x: [T], k: ~[U]] => [e]
                     IN RETURN v TO k
  *)
  | dcps_letfun:
    forall g t e u b,
    TT.typing (TT.decl_var t :: g) e u R ->
    ~TT.type_scheme R (TT.decl_var t :: g) e ->
    (* Hmmm... *)
    dcps (TT.decl_var (lift 1 0 t) :: PLACEHOLDER :: g) (lift 1 1 e) b ->
    (* TODO: derive c and types... *)
    dcps g (TT.abstraction t e) (ABS b void void)
  (*
    [G |- f e] = [f] { k<y: [Pi x: T.U]> = [e] { k<z: [T]> = y<z, k> } }

               = BIND y: [Pi x: T.U] = [f] IN
                 BIND z: [T] = [e] IN
                 CALL y WITH z TO k
  *)
  | dcps_dobind:
    forall g e f b c,
    dcps (PLACEHOLDER :: g) (lift 1 0 f) b ->
    dcps (PLACEHOLDER :: PLACEHOLDER :: g) (lift 2 0 e) c ->
    dcps g (TT.application f e) (APP b c void void).

Lemma TT_typing_cbv_dcps:
  forall g e b,
  dcps g e b ->
  exists t,
  TT.typing g e t R.
Proof.
  admit.
Admitted.

(* The lemma above cannot be proven as it stands.  Two of the three cases do
   hold: whenever the source term is a variable or an abstraction, the [dcps]
   rule which applies carries a typing premise which is enough (see the two
   goals below).  The remaining rule, [dcps_letfun]... rather, [dcps_dobind],
   carries NO typing premise whatsoever: from [dcps g (TT.application f e) _]
   one only learns that [f] and [e] are themselves translatable in contexts
   extended with the opaque [PLACEHOLDER], and nothing forces [f] to have a
   product type whose domain is the type of [e].  Note this cannot be turned
   into a refutation inside Rocq either: [PLACEHOLDER] is an [Axiom] of type
   [TT.decl] with no defining property, and every [dcps] derivation living in a
   context of the shape [PLACEHOLDER :: g] would ultimately require
   [TT.valid_env (PLACEHOLDER :: g) R], which is underdetermined.  The rule
   should be completed with the typing premises the (TODO) comment above asks
   for. *)

Local Goal
  forall g n b,
  dcps g (TT.bound n) b ->
  exists t,
  TT.typing g (TT.bound n) t R.
Proof.
  intros.
  inversion H; subst.
  now exists t.
Qed.

Local Goal
  forall g t e b,
  dcps g (TT.abstraction t e) b ->
  exists u,
  TT.typing g (TT.abstraction t e) u R.
Proof.
  intros.
  inversion H; subst.
  exists (TT.pi t u).
  now apply TT.typing_abs.
Qed.

(* TODO: prove that cbv_dcps is total for typed terms! *)

Local Notation V := void.

(* Quick sketch to help debugging; I will need a proper notation library later
   on. *)

Local Notation "b '{' ts '=' c '}'" :=
  (bind b ts c)
  (at level 200,
   b at level 200,
   format "'[v' b '//' '{'  ts  '=' '/  ' '[' c ']' '/' '}' ']'",
   only printing).

Local Notation "x xs" :=
  (jump x xs)
  (at level 199,
   format "'[v' x xs ']'",
   only printing).

Local Goal
  exists2 b,
  dcps [] TT.dependent_example1 b & b = V.
Proof.
  eexists.
  unfold TT.dependent_example1.
  eapply dcps_letfun.
  eapply TT.typing_abs.
  eapply TT.typing_abs.
  eapply TT.typing_abs.
  eapply TT.typing_app.
  eapply TT.typing_bound.
  admit.
  repeat constructor.
  now simpl.
  now vm_compute.
  eapply TT.typing_bound.
  admit.
  constructor.
  now simpl.
  now vm_compute.
  now vm_compute.
  admit.
  vm_compute.
  eapply dcps_letfun.
  eapply TT.typing_abs.
  eapply TT.typing_abs.
  eapply TT.typing_app.
  eapply TT.typing_bound.
  admit.
  repeat constructor.
  now simpl.
  now vm_compute.
  eapply TT.typing_bound.
  admit.
  constructor.
  now simpl.
  now vm_compute.
  now vm_compute.
  admit.
  vm_compute.
  eapply dcps_letfun.
  eapply TT.typing_abs.
  eapply TT.typing_app.
  eapply TT.typing_bound.
  admit.
  repeat constructor.
  now simpl.
  now vm_compute.
  eapply TT.typing_bound.
  admit.
  constructor.
  now simpl.
  now vm_compute.
  now vm_compute.
  admit.
  vm_compute.
  eapply dcps_letfun.
  eapply TT.typing_app.
  eapply TT.typing_bound.
  admit.
  repeat constructor.
  now simpl.
  now vm_compute.
  eapply TT.typing_bound.
  admit.
  constructor.
  now simpl.
  now vm_compute.
  now vm_compute.
  admit.
  vm_compute.
  eapply dcps_dobind.
  vm_compute.
  eapply dcps_return.
  eapply TT.typing_bound.
  admit.
  repeat constructor.
  now simpl.
  now vm_compute.
  admit.
  vm_compute.
  eapply dcps_return.
  eapply TT.typing_bound.
  admit.
  repeat constructor.
  now simpl.
  now vm_compute.
  admit.
  unfold LET, FUN, BIND, RET, CALL; simpl.
Admitted.

(* REFUTATION of the goal right above: the translation of an abstraction is
   always a [bind], never [void], so it cannot be equal to [V]. *)
Local Goal
  (exists2 b,
   dcps [] TT.dependent_example1 b & b = V) -> False.
Proof.
  intros (b, ?, ?).
  unfold TT.dependent_example1 in H.
  inversion H; subst.
  discriminate.
Qed.
