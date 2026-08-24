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
Require Import Local.Observational.
Require Import Local.TypeSystem.
Require Import Local.Pi.Graph.
Require Import Local.Pi.Calculus.
Require Import Local.Pi.Control.

Global Hint Unfold env_edge: cps.
Global Hint Resolve dual_is_involutive: cps.
Global Hint Resolve channel_equals_double_dual: cps.

Section Interpretation.

  (* We did not define base types in the typesystem for the pi-calculus, so we
     parametrize everything by some arbitrary interpretation for base types. *)
  Variable pi_base: type.

  (* Of course, since the type system requires types to be I/O alternating, so
     should be the case of anything that is taken to be the base type. *)
  Hypothesis pi_base_is_output: alternating O pi_base.

  (* The CPS-calculus is defined as higher-order, so we make a relation stating
     that a term is indeed some variable. *)
  Definition is_variable (k: pseudoterm) (n: nat): Prop :=
    k = bound n.

  Inductive interpret_type: pseudoterm -> type -> Prop :=
    | interpret_type_base:
      interpret_type base pi_base
    | interpret_type_negation:
      forall ts cs t,
      Forall2 interpret_type ts cs ->
      t = dual (channel I cs) ->
      interpret_type (negation ts) t.

  Inductive interpret: pseudoterm -> term -> Prop :=
    | interpret_jump:
      forall x xs n ns,
      is_variable x n ->
      Forall2 is_variable xs ns ->
      interpret (jump x xs) (output n ns)
    | interpret_bind:
      forall b ts c p cs q q',
      interpret b p ->
      interpret c q ->
      Forall2 interpret_type ts cs ->
      q' = lift 1 (length cs) q ->
      interpret (bind b ts c) (local_env p cs q').

  Local Notation pB := (pi_base).
  Local Notation cO cs := (channel O cs).
  Local Notation cI cs := (channel I cs).

  Local Goal
    (* TODO: give an example number here. *)
    let p :=
      (* \j.\x.\y.\z.
           (\h)((\k)(h@1<y@3, k@0, x@4>
                   | !k@0(a, b).h@3<b@0, j@7, a@1>)
              | !h@0(c, d, e).d@1<e@0, z@4>) *)
      (restriction
        (cI [pB; cO [dual pB; dual pB]; pB])
        (parallel
          (restriction
            (cI [pB; pB])
            (parallel
              (output 1 [4; 0; 3])
              (replication 0
                [pB; pB]
                (output 3 [1; 7; 0]))))
          (replication 0
            [pB; cO [dual pB; dual pB]; pB]
            (output 1 [4; 0]))))
    (* Check interpretation for example 1. *)
    in interpret Syntax.ex1 p.
  Proof.
    (* Holds trivially by construction. *)
    repeat econstructor.
  Qed.

  (* To be honest, it's amazing that this is true up to the same [k]; i.e., the
     same number of variables is introduced in head position for both CPS term
     and the resulting process for the interpretation. *)
  Local Goal
    forall b p,
    interpret b p ->
    forall k,
    converges b k <-> observable p k.
  Proof.
    induction 1; split; intros.
    - dependent destruction H1.
      unfold is_variable in H.
      dependent destruction H.
      constructor.
    - unfold is_variable in H.
      dependent destruction H.
      dependent destruction H1.
      constructor.
    - dependent destruction H3.
      apply observable_restriction.
      apply observable_parallel_left.
      now apply IHinterpret1.
    - unfold local_env in H3.
      dependent destruction H3.
      dependent destruction H3.
      + constructor.
        now apply IHinterpret1.
      + exfalso.
        inversion H3.
  Qed.

  Lemma interpret_generates_output:
    forall t c,
    interpret_type t c ->
    alternating O c.
  Proof.
    fix H 3.
    destruct 1.
    - apply pi_base_is_output.
    - subst; simpl.
      constructor.
      induction H0; simpl.
      + constructor.
      + constructor; auto.
        replace I with (inverse O) by auto.
        apply alternating_inverse_dual.
        now apply H with x.
  Qed.

  Lemma interpret_forall_generates_output:
    forall ts cs,
    Forall2 interpret_type ts cs ->
    Forall (alternating O) cs.
  Proof.
    induction 1; simpl.
    - constructor.
    - constructor; auto.
      now apply interpret_generates_output with x.
  Qed.

  Inductive interpret_env: list pseudoterm -> env -> Prop :=
    | interpret_env_nil:
      interpret_env [] empty
    | interpret_env_cons:
      forall t ts c cs k,
      interpret_type t c ->
      interpret_env ts cs ->
      k = (length ts) ->
      interpret_env (t :: ts) (overlay cs (env_singleton k c)).

  Lemma interpret_env_has_no_edges:
    forall g a,
    interpret_env g a ->
    forall i j,
    ~env_edge a i j.
  Proof.
    unfold env_edge; induction 1; intros i j He.
    - destruct He as (u, (v, He)).
      inversion He.
    - destruct He as (u, (v, He)).
      dependent destruction He.
      + apply IHinterpret_env with i j.
        now exists u, v.
      + unfold env_singleton in He.
        inversion He.
  Qed.

  Lemma interpret_env_bounded:
    forall g a,
    interpret_env g a ->
    forall n t,
    env_type a n t ->
    n < length g.
  Proof.
    unfold env_type; induction 1; simpl; intros.
    - inversion H.
    - dependent destruction H2.
      + apply IHinterpret_env in H2; lia.
      + unfold env_singleton in H2.
        dependent destruction H2.
        lia.
  Qed.

  Lemma interpret_env_complete:
    forall g a,
    interpret_env g a ->
    forall n,
    n < length g ->
    has_free_name a n.
  Proof.
    unfold has_free_name, env_type; induction 1; simpl; intros.
    - exfalso; lia.
    - destruct (Nat.eq_dec n k).
      + exists c.
        apply has_vertex_overlay_right.
        rewrite e; unfold env_singleton.
        constructor.
      + assert (n < length ts) by lia.
        destruct IHinterpret_env with n as (u, ?); auto.
        exists u.
        now apply has_vertex_overlay_left.
  Qed.

  Lemma interpret_env_unique:
    forall g a,
    interpret_env g a ->
    forall n t u,
    env_type a n t ->
    env_type a n u ->
    t = u.
  Proof.
    unfold env_type; induction 1; intros.
    - inversion H.
    - unfold env_singleton in H2, H3.
      dependent destruction H2; dependent destruction H3.
      + now apply IHinterpret_env with n.
      + exfalso.
        apply interpret_env_bounded with (n := n) (t := t0) in H0; auto.
        dependent destruction H3.
        lia.
      + exfalso.
        apply interpret_env_bounded with (n := n) (t := u) in H0; auto.
        dependent destruction H2.
        lia.
      + dependent destruction H2.
        dependent destruction H3.
        reflexivity.
  Qed.

  Lemma interpret_env_is_wellformed:
    forall g a,
    interpret_env g a ->
    env_wellformed a.
  Proof.
    intros g a H.
    constructor; intros.
    - exfalso.
      now apply interpret_env_has_no_edges with g a i j.
    - exfalso.
      now apply interpret_env_has_no_edges with g a i j.
    - now apply interpret_env_unique with g a i.
    - apply interpret_env_complete with g; auto.
      destruct H0 as (u, ?).
      apply interpret_env_bounded with (n := n) (t := u) in H; auto.
      lia.
  Qed.

  Lemma interpret_env_length:
    forall g a,
    interpret_env g a ->
    length g = introduced_vars a.
  Proof.
    unfold introduced_vars.
    induction 1; simpl.
    - reflexivity.
    - simpl in IHinterpret_env.
      rewrite <- IHinterpret_env.
      rewrite H1; lia.
  Qed.

  Lemma interpret_env_extend:
    forall ts cs,
    Forall2 interpret_type ts cs ->
    forall g a,
    interpret_env g a ->
    interpret_env (ts ++ g) (env_extend a (length g) cs).
  Proof.
    induction 1; simpl; intros.
    - assumption.
    - constructor.
      + assumption.
      + now apply IHForall2.
      + rewrite app_length.
        erewrite Forall2_length with _ l l'.
        * reflexivity.
        * eassumption.
  Qed.

  Lemma env_output_mode_has_no_edges:
    forall g,
    env_wellformed g ->
    has_output_mode g ->
    forall i j,
    ~env_edge g i j.
  Proof.
    intros g Hwf Hom i j He.
    apply env_wellformed_domain in He as (ts, Ht); auto.
    apply Hom in Ht.
    simpl in Ht.
    discriminate.
  Qed.

  Lemma local_coherence_union_edge:
    forall g,
    env_wellformed g ->
    has_output_mode g ->
    forall k t i j,
    union (env_edge (overlay g (env_singleton k (dual t))))
      (env_edge (connect (env_singleton k t) g)) i j ->
    i = k /\ has_free_name g j.
  Proof.
    unfold env_edge, env_singleton, has_free_name, env_type.
    intros g Hwf Hom k t i j [He | He].
    - exfalso.
      destruct He as (u, (v, He)).
      dependent destruction He.
      + apply env_output_mode_has_no_edges with g i j; auto.
        now exists u, v.
      + inversion He.
    - destruct He as (u, (v, He)).
      dependent destruction He.
      + inversion He.
      + exfalso.
        apply env_output_mode_has_no_edges with g i j; auto.
        now exists u, v.
      + dependent destruction H.
        split; auto.
        now exists v.
  Qed.

  Lemma local_environment_coherence:
    forall g,
    env_wellformed g ->
    has_output_mode g ->
    forall k,
    ~has_free_name g k ->
    forall t,
    alternating I t ->
    env_coherent
      (overlay g (env_singleton k (dual t)))
      (connect (env_singleton k t) g).
  Proof.
    constructor; intros.
    - unfold introduced_vars; simpl.
      apply Nat.max_comm.
    - unfold env_type in H3, H4.
      dependent destruction H3.
      + dependent destruction H4.
        * exfalso.
          dependent destruction H4.
          apply H1; now exists t1.
        * (* We have a unique output type, so [t1 = t2], and they compose. *)
          exists t1.
          rewrite env_wellformed_unique with g t2 t1 i; auto.
          apply H0 in H3.
          destruct t1; simpl in H3; subst.
          now apply type_composition_oo with ts.
      + dependent destruction H4.
        * dependent destruction H3.
          dependent destruction H4.
          (* Trivial since t2 is an input type. *)
          exists t2; destruct t2.
          dependent destruction H2; simpl.
          apply type_composition_oi with (map dual ts);
          eauto with cps.
        * exfalso.
          dependent destruction H3.
          apply H1; now exists t2.
    - intro x.
      constructor; intros.
      (* Trivially acyclic: all edges we have are from [k] to [|g|]! *)
      constructor; intros z Hz.
      exfalso.
      apply local_coherence_union_edge in H3 as (?, ?); auto.
      apply local_coherence_union_edge in Hz as (?, ?); auto.
      apply H1.
      now subst.
  Qed.

  Lemma interpretation_preserves_typing:
    forall b p,
    interpret b p ->
    forall g a,
    TypeSystem.typing g b void ->
    interpret_env g a ->
    Control.typing O p a.
  Proof.
    induction 1; intros.
    - admit.
    - subst.
      dependent destruction H3.
      unfold local_env.
      eapply typing_iso.
      + apply typing_res.
        * eapply typing_par.
          --- apply IHinterpret1 with (g := negation ts :: g).
              +++ assumption.
              +++ constructor; eauto.
                  econstructor; eauto.
          --- (* This lifting in q, which means that a continuation doesn't
                 appear free in its own definition, is remarkably convenient in
                 here. It arises by the translation, syntactically, and it is
                 required by the type system! *)
              apply typing_in with (g := a).
              +++ eapply IHinterpret2.
                  *** eassumption.
                  *** rewrite <- interpret_env_length with g a by auto.
                      now apply interpret_env_extend.
              +++ admit.
              +++ now apply interpret_forall_generates_output with ts.
          --- replace (1 + introduced_vars a - 0 - 1) with
                (introduced_vars a) by lia.
              rewrite interpret_env_length with g a by auto.
              (* This lift becomes a no-op! *)
              rewrite lifting_over_introduced_vars_is_noop by auto.
              admit.
          --- constructor.
        * constructor.
          now apply interpret_forall_generates_output with ts.
        * replace (1 + introduced_vars a - 0 - 1) with
            (introduced_vars a) by lia.
          (* We can simplify this a bit. *)
          rewrite lifting_over_introduced_vars_is_noop by auto.
          apply env_composition_vertex_inversion.
          admit.
      + replace (1 + introduced_vars a - 0 - 1) with (introduced_vars a) by lia.
        admit.
  Admitted.

  (* REFUTATION.  The lemma above is false as stated.  Its conclusion is a
     typing judgement in the *output* mode, but the typing relation defined in
     [Control.v] never derives such a judgement: the free output rule
     ([typing_out]) is commented out in there, and consequently
     [typing_mode_is_input] proves that [typing m p g -> m = I].  So the
     conclusion [Control.typing O p a] is uninhabited, while the hypotheses are
     perfectly satisfiable: the CPS-term [jump 0 []] is well typed in the
     environment [[negation []]], it is interpreted by the process [output 0 []]
     and the environment [[negation []]] is interpreted by the action type
     [overlay empty (env_singleton 0 (dual (channel I [])))].  The statement can
     only be repaired by restoring the missing output rule of the type system
     (or by weakening the conclusion to some derivable mode). *)

  Local Goal
    (forall b p,
     interpret b p ->
     forall g a,
     TypeSystem.typing g b void ->
     interpret_env g a ->
     Control.typing O p a) -> False.
  Proof.
    intros H.
    assert (Control.typing O (output 0 [])
      (overlay empty (env_singleton 0 (dual (cI []))))) as Hbad.
    - apply H with (b := jump 0 []) (g := [negation []]).
      + constructor.
        * reflexivity.
        * constructor.
      + apply typing_jump with (ts := []).
        * constructor.
          --- repeat constructor.
          --- constructor.
        * constructor.
      + constructor.
        * apply interpret_type_negation with (cs := []).
          --- constructor.
          --- reflexivity.
        * constructor.
        * reflexivity.
    - apply typing_mode_is_input in Hbad.
      discriminate.
  Qed.

  (* The goal above is indeed the verbatim statement of the lemma. *)
  Check (interpretation_preserves_typing:
    forall b p,
    interpret b p ->
    forall g a,
    TypeSystem.typing g b void ->
    interpret_env g a ->
    Control.typing O p a).

  Lemma interpretation_reflects_typing:
    forall b p,
    interpret b p ->
    forall g a,
    Control.typing O p a ->
    interpret_env g a ->
    TypeSystem.typing g b void.
  Proof.
    (* TODO: I suspect we'll need an equivalent type system to make this work,
       where the typing rules follow the structure of the terms by subsuming
       both graph isomorphism and local weakening. Alternatively, this could be
       seem as an induction scheme for the original type system (indeed, I
       should define it as one). *)
    (* NOTE (vacuity!): as it stands, the typing relation of [Control.v] can
       never derive the output mode: the rule [typing_out] is commented out in
       there, so [typing_mode_is_input] shows that every derivable judgement is
       in mode [I].  Hence the hypothesis [Control.typing O p a] below is
       absurd, and the lemma holds vacuously.  Once the missing free output
       rule is added back to the type system, this proof will have to be
       redone by an actual induction. *)
    intros b p Hi g a Ht He.
    exfalso.
    apply typing_mode_is_input in Ht.
    discriminate.
  Qed.

  Theorem control_calculus_typing_correspondence:
    forall b p,
    interpret b p ->
    forall g a,
    interpret_env g a ->
    TypeSystem.typing g b void <-> Control.typing O p a.
  Proof.
    split; intros.
    - now apply interpretation_preserves_typing with b g.
    - now apply interpretation_reflects_typing with p a.
  Qed.

End Interpretation.
