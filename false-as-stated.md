# Theorems that are false as stated

Lemmas found to be **refutable as written** while discharging the project's
`Admitted.` obligations. Each was machine-checked against Rocq.

**These are deliberately left `Admitted.` and MUST NOT be used in any proof.**
Their statements have not been altered — fixing them is a call for the author,
since the right repair may change what downstream results can claim.

---

## 1. `context_remove_binding_switch_bindings_simplification`

* **Location:** `theories/Reduction.v:1555`
* **Status:** left `Admitted.`, statement untouched

```coq
Lemma context_remove_binding_switch_bindings_simplification:
  forall h k,
  context_remove_binding k (context_switch_bindings k h) =
    context_remove_binding (S k) h.
```

### Counterexample

Take `h := context_left context_hole [] (bound 1)` and `k := 0`.

```
Eval vm_compute in
  context_remove_binding 0 (context_switch_bindings 0 (context_left context_hole [] (bound 1))).
    = context_left context_hole [] 0

Eval vm_compute in
  context_remove_binding 1 (context_left context_hole [] (bound 1)).
    = context_left context_hole [] 1
```

Both sides are closed terms and reduce to syntactically distinct values, so
the equation fails.

Walking through it: `switch_bindings 0 (bound 1) = bound 0`, and then
`subst (bound 0) 0 (bound 0) = bound 0`, giving the left side. On the right,
`subst (bound 0) 1 (bound 1) = lift 1 0 (bound 0) = bound 1`.

### Machine-checked refutation

Run from any proof state in `theories/Reduction.v` after line 1583, this
closes an arbitrary goal — i.e. the lemma entails `False`:

```coq
assert (F := context_remove_binding_switch_bindings_simplification
               (context_left context_hole [] (bound 1)) 0).
vm_compute in F.
discriminate F.
```

### Why it is wrong, and what a repair would need

The statement is missing a freeness side condition. The continuation `c` in a
`context_left`/`context_right` node lives under one extra binder, so removing
binding `k` after switching is only sound when the switched variable does not
actually occur there. The term-level analogue at `theories/Equational.v:596`
carries exactly such a hypothesis (`not_free (1 + k) b`); the context-level
version dropped it. A correct statement would require something like
`not_free_context (S k) h`.

Note this is a *stronger* requirement than it appears: adding the hypothesis
is not merely cosmetic, since callers must then discharge it.

### Impact

None. The only consumer was the pre-existing partial proof of
`float_free_continuation_into_context`, which has been reworked to use a
correctly-stated addition instead — `context_subst_right_cycle_simplification`,
bridged to contexts by `context_switch_bindings_behavior`
(`context_switch_bindings k = context_right_cycle 1 k`). `Print Assumptions
float_free_continuation_into_context` confirms it does not depend on this
lemma.

---

## 2–5. Four lemmas in `theories/Residuals.v`

All four are left `Admitted.` with their statements untouched. Each now carries
a **machine-checked** refutation in the file itself, written as

```coq
(* REFUTATION. ... *)
Local Goal (<statement copied verbatim>) -> False.
Proof. ... Qed.
```

The whole file cold-compiles with `errors: []`, so every one of these `Qed.`s
is kernel-verified. I checked mechanically that none of the refutation proofs
uses `sigma`, `autorewrite with sigma`, or any other suspect statement — they
stand on their own.

### 2. `residuals_apply_parameters` — `theories/Residuals.v:584` (refutation at :642)

False whenever `k > 0`. An environment entry sitting *below* the cut-off `k`
must have its stored redex substituted as well, but the conclusion reuses
`g`'s entries verbatim.

Counterexample: `h = [Some (0, redexes_bound 0); None]`,
`g = [Some (0, redexes_bound 0)]`, `xs = [bound 3]`, `k = 1`, on the jump
`redexes_jump true (bound 0) []`. The conclusion demands the residual
`redexes_bound 4`, while `residuals_is_unique` (proven, `Residuals.v:404`)
forces `redexes_bound 1`.

*Mitigation shipped:* `residuals_apply_parameters_zero` (with the general
`residuals_apply_parameters_aux`) is proven and is a drop-in at every call
site, since all of them instantiate `k := 0`.

### 3. `generalized_regularity_preservation` — refutation at `Residuals.v:1766`

Nothing in the statement ties the environment `h` — which backs `a`'s marks —
to `g`. Counterexample: `g = q = []`, `a = redexes_jump true (bound 0) []`.

*Mitigation shipped:* `generalized_regularity_preservation_fixed`, proven, and
verified to close `regularity_preservation` with an identical one-liner.

### 4. `generalized_regular_subset` — refutation at `Residuals.v:1795`

The `forall h` is too strong: a marked jump needs a corresponding entry in `h`,
which fails for `h = []`.

*Mitigation shipped:* `generalized_regular_subset_fixed`, proven, and verified
to close `regular_subset` with an identical one-liner.

### 5. `development_reduces_weight` — `theories/Residuals.v:1992` (refutation at :1949)

A stored continuation may mark a jump to *its own parameter*, which has weight
zero because parameter slots are `blank`; contracting it substitutes an
argument variable that does carry weight. The counterexample yields `1 < 1`.

No mitigation — this one needs real new theory (environment-monotonicity of
`redexes_weight`, plus a weight/substitution lemma resting on a regularity
invariant for `g`). Notes are in the handoff.

### Consequence for confluence

`step_is_confluent` reaches `cube`, `partial_development`,
`regularity_preservation` and `regular_subset`, which currently go through the
false statements 2–4. Rewiring those four call sites to the proven `_fixed` /
`_zero` replacements would discharge three of these axioms outright. That was
deliberately **not** done here: it means editing proofs of results that are
already `Qed.`, which is the author's call, not ours.

---

# Part II — Unprovable as stated (independent, NOT refutable)

A different failure mode from Part I. These statements are **not false** — no
counterexample can be derived inside Coq, because the axioms they rest on are
consistent. They are simply **not derivable** from what the file declares.
The argument is model-theoretic and therefore cannot be machine-checked in
Coq itself; what I verified mechanically is the premise it rests on.

## 6–8. Three lemmas in `theories/Lambda/PlotkinCBV.v`

`theories/Lambda/PlotkinCBV.v:696` declares

```coq
Axiom R: relation pseudoterm.
```

and its **only** declared properties are `R_bind_left` (`:698`),
`R_bind_right` (`:701`) and `R_lift` (`:704`). I checked mechanically that
nothing anywhere else in `theories/` constrains `R`.

All three properties are satisfied **vacuously by the empty relation**, and
also by the total relation. So both `R := empty` and `R := total` are models of
everything the file assumes about `R`. Any statement whose truth differs
between those two models is independent of the theory, and no proof of it can
exist without changing the statement.

| lemma | line | why no proof exists |
|---|---|---|
| `cbv_simulates_betav` | :743 | Concludes `rt(R) b c`. Under `R := empty`, `rt(R)` is equality — but for `e := bound 0`, `x := bound 0` the two CPS terms are a `bind` and a `jump`, which are distinct. |
| `adequacy_only_if` | :1231 | Second hole needs `rt(R) b c |- cps_terminates b`. Under `R := total` the hypothesis is vacuous, so it would have to hold for *every* `b`. (Its first hole, `closed y`, is genuinely provable but does not close the lemma.) |
| `cbv_strong_normalization` | — | Needs `rt(R) x c |- t(step) x c`; same argument as above. |

Rewriting these from scratch does not help: the repository contains no strong
normalization theorem for the source calculus, and the file's own comments
explain that one-step simulation genuinely fails for call-by-value — the CPS
images are related by *floating* / structural equivalence, not by reduction.

The repair is to replace the opaque `Axiom R` with a concrete relation. That is
a statement change, so it was deliberately not attempted. All three are left
`Admitted.`

Also still open in that file, but for ordinary reasons rather than
unprovability — `sn_essential_sn_head` (the `essential_link` case is not a head
step, so `SN_ind` gives nothing and no measure decreases),
`normal_form_preservation` (downstream of it), `adequacy_if` (needs a real
simulation), and `lambda_sn_implies_beta_normal_form` (needs `bar`, itself
`Admitted` in `PlotkinCBN.v`). Details and two candidate cruxes are in the
handoff notes.

---

# Part I (continued) — further refuted statements

## 9–12. Four in `theories/Observational.v`

Each refutation is a proven `*_is_unsound` lemma near the end of the file
(`:1245`, `:1256`, `:1273`, `:1323`), stating `(<statement verbatim>) -> False`.
The file cold-compiles with `errors: []`, and I checked mechanically that no
refutation depends on `sigma` or on any suspect statement.

| lemma | line | counterexample |
|---|---|---|
| `diverges_subst` | :941 | `bound 0` diverges, yet `subst (jump 0 []) 0 (bound 0)` *is* `jump 0 []`, which converges at 0 |
| `diverges_apply_parameters` | :952 | same witness: `apply_parameters [jump 0 []] 0 (bound 0) = jump 0 []` |
| `barb_sema` | :723 | the (ETA) instance `[bind 0 [] (jump 0 []) == 0]` is separated by the context `bind (jump 0 [jump 1 []]) [void] □`: filled with `0` it converges at 0, filled with `bind 0 [] (jump 0 [])` it gets stuck |
| `omega_law` | :1035 | `bound 0` and `bound 1` both diverge, but one context converges at 0 on the first and diverges on the second |

**Important caveat.** All four counterexamples put a bare `bound n` where a
*command* is expected — i.e. they exploit pseudoterms that are not well-formed
commands. So the honest reading is that these statements are false **over the
full `pseudoterm` domain they are stated on**, and are plausibly recoverable by
restricting to well-formed or typed commands. They are wrong as written, but
the underlying mathematics is not necessarily wrong.

Separately, `omega_law`'s pre-existing partial proof is broken independently of
this: `clear H0; generalize dependent c` discards `diverges c`, leaving a goal
that is false even for a repaired statement.

### Taint: `diverges_from_jump`

`diverges_from_jump` (`Observational.v:1140`, already `Qed.`) applies
`diverges_apply_parameters` at `:1157` — it is proved *from* a false statement.
Its proof needs redoing and its statement re-checking.

## 13–15. Three in `theories/Machine.v`

`heap_to_context` has two defects, both anticipated by the author's own
`TODO: add renaming constraints`: undefined/suspended slots collapse to
`context_hole`, discarding the rest of the heap; and a closure body is placed
*inside* its own heap's binders and *under* the parameters, whereas the machine
runs it with the arguments innermost and the closure heap afterwards — exactly
swapped.

| lemma | line | refutation in file |
|---|---|---|
| `heap_to_context_app` | :1402 | `heap_to_context_app_is_false` (:1497) — `r=[value_undefined]`, `s=[value_closure [] [] void]`: LHS `context_hole`, RHS `context_left context_hole [] void` |
| `heap_to_context_preserves_jumps` | :1558 | `heap_to_context_preserves_jumps_is_false` (:1509) |
| `heap_to_context_preserves_semantics` | :1600 | `heap_to_context_preserves_semantics_is_false` |

The last two rest on a shared explicit counterexample (`counterexample_big`,
`counterexample_term`, `counterexample_head`, `counterexample_diverges`, from
`:1439`): the machine halts, but `heap_to_context r c` head-reduces to
`omega { void = omega }` and diverges.

### Taint: `machine_correctness` and everything above it

Verified by direct inspection of the proof scripts:

```
heap_to_context_preserves_semantics   (FALSE, Admitted)
  -> big_implies_head_evaluation      (Qed., Machine.v:1602)
  -> machine_correctness              (Qed., Machine.v:1616)  [pre-existing]
  -> machine_semantics_preserves_barb, machine_equiv_characterization
```

`machine_correctness` was **already** in this state before this work started.
The two lemmas proven here inherit the taint because they call it. They are
therefore correct *conditionally* on a statement now known to be false, and
must not be relied on until either `heap_to_context` is fixed or
`big_implies_head_evaluation` is reproved directly for the empty heap (the
`r = []` instance it actually needs is presumably true).

---

# Part III — the root cause: `subst_equiv` over-quantifies

## 16–19. Three sigma laws in `theories/Substitution.v`, plus one anonymous goal

This is the most consequential finding in this file, because these three laws
are registered in the **`sigma` rewrite hint database** (`Substitution.v:1294`,
`:1300`, `:1301`), so they leak into results all over the project without any
file ever naming them.

### The defect

`theories/Substitution.v:191`:

```coq
Definition subst_equiv {Y} (s t: substitution): Prop :=
  forall X, forall vY: @dbVar Y, forall tXY, forall tYY,
  forall vYLaws, forall tXYLaws, forall tYYLaws,
  forall (k: nat) (x: X),
  inst_rec s k x = inst_rec t k x.
```

It **re-quantifies** `vY` / `tXY` / `tYY` *inside itself*. But the substitutions
being compared already contain `Y`-elements built with the **ambient** instance
— e.g. the `var n` inside `subst_app [var n] (subst_lift i)`. So `s ~ t` asserts
that the two agree under *every* lawful instance, while the terms inside them
were built with one particular instance. Nothing pins `var` down.

Concretely: build the substitution at the canonical `nat` structure, then read
the resulting equivalence back at a **swap** structure (`var := sw`,
`traverse f k x := f k (sw x)` where `sw` exchanges 0 and 1). That instance is
lawful — `sigma_swVarLaws` and `sigma_swTraverseLaws` are **proven** in the
file, all four `dbTraverseLaws` fields — and the laws collapse.

### The four refutations

Each is a `Local Goal (<statement>) -> False. ... Qed.` after `End Tests.`
(`:1905`, `:1934`, `:1961`, `:2000`). The file cold-compiles with `errors: []`.

| refuted | contradiction reached |
|---|---|
| `subst_VarShift` | `0 = 1` |
| `subst_MapEnv` | `2 = 1` |
| `subst_SCons` | `0 = 1` |
| anonymous "Phi-sigma-transition" `Local Goal` (declared `:1727`, `Admitted` `:1742`) | `1 = 0` |

Verbatim-ness is **mechanically** established, not eyeballed:
`Check (subst_VarShift : <the Local Goal's proposition>)` is accepted, so the
proposition is definitionally identical to the lemma's type. Same for
`subst_MapEnv` and `subst_SCons`. I re-ran that check independently.

The fourth is a *different* bug and nothing to do with `subst_equiv`: its
hypothesis `j <= k + 1` is one unit too weak. It holds for `j <= k`; at
`j = k + 1` the truncated subtraction `k - j` clamps to 0 and hides the failure.

### Blast radius — confirmed by kernel, not by grep

`Print Assumptions` (my own independent runs, from before this work started,
agree):

| result | file | refuted axiom it actually uses |
|---|---|---|
| **`consistency`** | `Normalization.v` | `subst_VarShift` **and** `subst_MapEnv` |
| **`step_is_confluent`** | `Confluence.v` | `subst_MapEnv` |
| `subst_addition_distributes_over_itself` | `Metatheory.v` | `subst_MapEnv` |

So the flagship consistency theorem and the headline confluence theorem
currently rest on statements that are false as written.

**This is a statement bug, not a mathematical one.** The intended content of
the sigma laws — that they hold for the ambient instance — is almost certainly
true, and the agent reports all three become provable with the machinery now in
the file once `subst_equiv` is restated over the ambient instance. Nothing here
suggests the underlying calculus is wrong.

Contamination is real but **not universal**. `Metatheory.lift_lift_permutation`,
for instance, depends only on `subst_ShiftLift1B`, `subst_Lift1A` and
`subst_Lift1B` — all three now proven, so it is fully repaired.
`Substitution.v` itself is structurally clean: all 43 of its `sigma` uses are
test `Goal`s, and no exported lemma in the file is proved with it. The leak is
purely through the hint database, and must be measured per result rather than
assumed.

### Calibration: the `sigma` taint is pre-existing, not introduced

Worth stating plainly, so nobody mistakes new work for new damage.
`Equational.sema_contr` is proven at HEAD and was never touched by this run.
`Print Assumptions sema_contr` returns a 15-axiom set that **already includes
`subst_VarShift` and `subst_MapEnv`** — identical to the set for the
`sema_float_left` proved here.

So any proof in this project that closes via the `sigma` tactic already
depended on the refuted laws before this work began. New proofs that use
`sigma` inherit exactly the same baseline and add nothing to it. Demanding that
new proofs avoid `sigma` would hold them to a standard no existing proof in the
project meets; the correct fix is upstream, in `subst_equiv`.

(Note these listings still show the 22 laws proven in this session as axioms,
because the `.vo` files on disk are HEAD builds. Those entries disappear on
rebuild. Only `subst_VarShift`, `subst_MapEnv` and `subst_SCons` are permanent.)

---

## 20. `env_hiding_preserves_wellformedness` in `theories/Pi/Control.v`

* **Location:** `theories/Pi/Control.v:326`
* **Status:** left `Admitted.`, statement untouched; a machine-checked
  `Local Goal ... -> False.` sits immediately after its `Admitted.`

```coq
Lemma env_hiding_preserves_wellformedness:
  forall g,
  env_wellformed g ->
  forall n,
  env_wellformed (env_hiding g n).
```

### Root cause

The Boolean predicate in

```coq
Definition env_hiding (g: env) (n: nat): env :=
  (* Keep vertices smaller or equal to n. *)
  graph_induce (fun v => n <=? fst v) g.
```

is inverted with respect to the comment above it: `n <=? fst v` **keeps** the
vertices whose de Bruijn level is at least `n` and drops all the smaller ones.
The intended predicate is `fst v <=? n` (or `fst v <? n`).  Hiding therefore
destroys the `env_wellformed_sequential` invariant, which demands that the set
of free names be downward closed.

### Counterexample

`g := overlay (vertex (0, channel O [])) (vertex (1, channel O []))` — which is
well formed: no edges, a single type per name, and its names `{0, 1}` are
downward closed — together with `n := 1`.

```
Eval vm_compute in
  env_hiding (overlay (vertex (0, channel O [])) (vertex (1, channel O []))) 1.
    = overlay empty (vertex (1, channel O []))
```

The result has the free name `1` but not `0`, so
`env_wellformed_sequential` fails for `n = 1`, `m = 0`.

Verbatim-ness was established mechanically with

```coq
Check (env_hiding_preserves_wellformedness :
  forall g, env_wellformed g -> forall n, env_wellformed (env_hiding g n)).
```

### Downstream

`typing_env_wellformed` (`theories/Pi/Control.v:738`) discharges its
`typing_res` case with `now apply env_hiding_preserves_wellformedness`, so it
cannot be closed until `env_hiding` is repaired.  (It is independently blocked
by the unconstrained `Axiom env_composition`; see the notes in the file.)

---

## 21. `interpretation_preserves_typing` — `theories/Pi/Interpretation.v:380`

Left `Admitted.` with a machine-checked refutation directly below it;
verbatim-ness witnessed by an accepted `Check` ascription.

Counterexample: `b := jump 0 []`, `p := output 0 []`, `g := [negation []]`,
`a := overlay empty (env_singleton 0 (dual (channel I [])))`. All three
hypotheses hold, while the conclusion `Control.typing O p a` contradicts
`Control.typing_mode_is_input`.

**Root cause, and why this one is probably temporary.** `theories/Pi/Control.v:926`
has the free-output rule commented out:

```coq
  (* | typing_out:
```

With `typing_out` gone, `typing_mode_is_input` holds — mode `O` is never
derivable — so any statement concluding `typing O …` is unprovable while its
hypotheses stay satisfiable. The pre-existing partial proof could never have
closed either: it routes through `typing_par`, which needs
`mode_composition I I O`.

So this is not a mathematical error but an artifact of a typing relation that
is mid-refactor. Restoring `typing_out` should make the statement provable
again, and that is the author's call.

### Related: a vacuous proof

`interpretation_reflects_typing` (`:482`) is genuinely `Qed.` in this session,
but it is **vacuous** for the same reason — its hypothesis
`Control.typing O p a` is uninhabited. A comment saying so was added at the
proof. When `typing_out` is restored this proof will break and will need a real
induction. It is recorded here so nobody mistakes it for a substantive result.

---

## 22–24. The three `dset_family_setoid` obligations — `theories/DSet.v:302,306,310`

**Unprovable, not false** (Part II category). Both models are machine-checked
in the file itself, at `theories/DSet.v:245-296`.

`theories/DSet.v:239` declares a bare parameter:

```coq
  (* TODO: we need to define the notion of equality on families... *)

  Axiom dset_family_equiv:
    forall G: dset, dset_family G -> dset_family G -> Prop.
```

The author's own TODO says this is a placeholder. Nothing constrains it:
`dset_family_equiv` occurs only in its own declaration, in
`setoid_equiv := dset_family_equiv G`, and downstream at
`theories/Constructions/DSetModel.v:81`.

The three obligations are reflexivity, symmetry and transitivity of that
relation, so they are independent of the theory:

* **Model A — total relation** (`fun _ _ _ => True`): all three hold. Checked
  by a `Local Goal` proving refl/sym/trans of `fun _ _ => True`.
* **Model B — empty relation** (`fun _ _ _ => False`): reflexivity is refuted,
  because `dset_family G` is inhabited for every `G: dset`. That inhabitation
  is proved constructively as `dset_family_const` (the constant family
  `fun _ => G` with identity transports, **axiom-free**), and a second
  `Local Goal` derives `False` from reflexivity under this reading.

The fix is to replace the placeholder `Axiom` with a real pointwise
equivalence, which is a statement change and therefore out of scope here.

---

## 25. `conv_inst` — `theories/Constructions/Conversion.v:734`

Left `Admitted.` with a machine-checked refutation immediately below it
(`:744`), plus an accepted `Check (conv_inst : <statement>)` ascription at
`:769` proving the refuted proposition is exactly the lemma's type. The
refutation is axiom-free, and the file cold-compiles with `errors: []`.

```coq
Lemma conv_inst:
  forall g e f, conv g e f -> forall s, conv g (inst s e) (inst s f).
```

**Why it fails.** `conv` is indexed by an environment `g`, and `step_delta`
unfolds a variable by using the definition stored in `g`. An arbitrary
substitution replaces that variable while `g` stays fixed, so the justification
for the conversion is destroyed.

Concretely, with `g = decl_def bool_tt boolean :: nil`, `conv g (bound 0)
bool_tt` holds by delta. Applying `s = subst_cons bool_ff subst_ids` yields
`conv g bool_ff bool_tt`, which is refuted because neither boolean constant has
any `step` at all.

A correct statement would have to transport the environment along the
substitution rather than hold `g` fixed.

### Also in this file: pre-existing dead code

`conv_context` (~`:651`) sits inside a `(* ... *)` block in HEAD, carrying the
author's own note `TODO: not true, since e and f may delta-reduce!`. Left
untouched. The `admit.` tokens at `:450` and `:656` are inside pre-existing
commented-out proof sketches, not live obligations.

---

## 26–27. `cumul_pi_inv` and `cumul_antisym` — `theories/Constructions/Cumulativity.v:63, :72`

Both left `Admitted.` with axiom-free machine-checked refutations appended
(`:159-177` and `:206-223`), each with an accepted verbatim `Check` ascription
(`:179`, `:225`). The file cold-compiles with `errors: []`, and the whole diff
is a pure append — nothing above `End Cumulativity.` was touched.

**Why they are refutable rather than merely unprovable.** `cumul` is
parameterised by a section `Variable R: typing_equivalence`, constrained only
by `equivalence (R g)`. Because `Admitted.` discharges *all* section variables,
both lemmas genuinely quantify over an arbitrary `R` — so unlike an opaque
`Axiom`, `R` can be instantiated and a counterexample constructed.
`cumul_refl` injects that arbitrary `R` into `cumul` while `cumul_iset` /
`cumul_type` climb universes, so `cumul R` is not a subrelation of any
structural order.

* **`cumul_pi_inv`** — take `Rpi` = the kernel of a function sending
  `pi boolean boolean ↦ type 0` and `pi boolean bool_tt ↦ type 1`. Then
  `pi boolean boolean ~ type 0 ≤ type 1 ~ pi boolean bool_tt`, yet
  `cumul Rpi [decl_var boolean] boolean bool_tt` is impossible — the supporting
  `Rpi_cumul_boolean` shows `cumul Rpi` preserves "maps to `boolean`".
* **`cumul_antisym`** — take `Ra` = the kernel of a function sending
  `type 2 ↦ type 0`. Then `type 0 ≤ type 1` and `type 1 ≤ type 2 ~ type 0`,
  but `Ra nil (type 0) (type 1)` reduces to
  `sort_term (type 0) = sort_term (type 1)`.

Supporting lemmas added, all proven and axiom-free: `Rpi_is_equiv`,
`pi_inv_cex_pi_not_boolean`, `Rpi_cumul_boolean`, `Ra_is_equiv`.

Note the four `admit.` tokens at `:69`, `:88`, `:91`, `:95` are **pre-existing
in HEAD**, inside the two lemmas' original proof bodies. Also worth recording:
`Local.Constructions.Confluence` is deliberately not imported here (its
`Require` at `:14` is commented out), so the sort/pi discrimination lemma that
might rescue these statements is not even reachable from this file.

---

## 28. `inner_computations` — `theories/Lambda/ANF.v`

```coq
forall e1 e2, anf e1 e2 -> rst(full) e1 e2
```

Left `Admitted.` with an axiom-free machine-checked refutation appended, and
an accepted verbatim `Check` at `:935`.

**Why it fails.** The first case of `anf` is `anf_etav` (eta-v), but `full` is
plain full **beta** — `Local.Lambda.Calculus` deliberately builds it without
eta. Take `V := bound 1`, which is a value and is not free at 0. Then both
`abstraction base (application (bound 1) (bound 0))` and `bound 1` are
`full`-normal, so Church-Rosser forces them equal, which is a contradiction.

So the statement asks eta-v to be derivable from a theory that has no eta.
Repairing it means either adding eta to `full` or restricting `anf`, both of
which are statement changes.

### A methodological note worth keeping

The refutation was initially **worthless** and the agent caught it. The
inherited de Bruijn bookkeeping closed with `now sigma`, which silently pulled
the refuted `Substitution.subst_MapEnv` in through the `sigma` rewrite
database — so the "refutation" rested on a false axiom and proved nothing.

The fix was to reprove `cr_lift_subst`, `cr_subst_subst`, `cr_subst_bound_eq`
and `cr_subst_bound_gt` by hand, using `Transparent Substitution.lift/.subst/
.inst_rec` plus structural induction (the technique from `PlotkinCBN.v`).
`Print Assumptions` on `full_is_church_rosser` and
`uniqueness_of_full_normal_form` now reports only `Set is impredicative`, which
I verified independently.

**Generalisable lesson:** any refutation that goes through `sigma` is
worthless in this project, because `sigma` can silently supply a false law.
Refutations must be checked axiom-free, not merely `Qed.`-closed.

### Valuable by-product

Closing this out produced a complete, **axiom-free** Tait/Martin-Löf
parallel-reduction confluence development for the lambda calculus, none of
which existed before: `pbeta`, `cr_dev`, `pbeta_lift`, `pbeta_subst`,
`pbeta_triangle`, `pbeta_has_diamond`, `pbeta_is_confluent`,
`full_implies_pbeta`, `pbeta_implies_rt_full`,
`rt_full_and_rt_pbeta_coincide`, `full_is_confluent`,
`full_is_church_rosser`, `rt_full_from_normal`,
`uniqueness_of_full_normal_form`, plus a dozen de Bruijn lemmas.

---

## 29. The `preservation_technique` route for `struct` is dead

Not an `Admitted.` in the codebase, but a **negative result about a proof
strategy**, recorded here because it was the main hope for closing
`Normalization.v` and it is now machine-checked as impossible.

`theories/Structural.v` now proves, as named theorems:

```coq
struct_is_not_a_beta_simulation      (* axiom-free *)
struct_is_not_a_parallel_bisimulation (* only Eqdep.Eq_rect_eq *)
```

plus four `(* REFUTATION *) Local Goal ... -> False` blocks, including one for
`diagram parallel struct rt(struct) parallel` — **the first obligation of
`Conservation.preservation_technique`** — with verbatim-ness witnessed by an
accepted `Check (preservation_technique struct : ...)` ascription.

**Why.** FLOAT_RIGHT changes *which continuation a jump copies*: `M` becomes
`M { N }`. So a single jump duplicates a binder on one side and not the other.
Floating preserves `size` (proved here as `struct_size`), so `rst(struct)` can
never close that gap. The witness is
`cex_b = bind (bind (jump 0 nil) nil (jump 0 nil)) nil (jump 3 nil)`, with
`cex_d` its FLOAT_RIGHT image and `cex_c` its one-jump reduct.

`struct_is_not_a_beta_simulation` is unconditional: **no** technique that keeps
`struct` / `rt(struct)` / `rst(struct)` as an invariant can work. Adding DISTR
does not rescue it either — that would need a "CONTR at depth" law which
`Equational.v` does not have.

### Correction to the earlier survey

An earlier handoff claimed four `Normalization.v` admits were waiting on
`struct_preserves_sn`, and that claim was repeated in several commit messages
here. It is **wrong**. `Normalization.v` has ten `admit.` markers inside four
`Admitted.` lemmas; the six surveyed are at L768, L789, L824, L897, L993 and
L998. Of these, L897 is *literally a (DISTR) instance* (the file's own comment
says so), L824 is DISTR-shaped, and L993/L998 are (CONTR). Since `struct` is
float-only, even a proven `struct_preserves_sn` would have closed at most L768
and L789 — both transp-FLOAT_RIGHT wrapped in a context, for which
`rst_struct_context` (proved here) is the missing plumbing.

**Zero `Normalization.v` admits are closable by this route today.**

### Reusable positives from the attempt

`rt_struct_context`, `rst_struct_context` (context congruence, needed by every
Normalization obligation), and the size family `struct_size_lift`,
`struct_size_subst_bound`, `struct_size_switch_bindings`,
`struct_size_remove_binding`, `struct_size_right_cycle`, `struct_size`,
`rst_struct_size`.

The handoff ranks four next steps; the most promising is to repair
`Residuals.development_reduces_weight` (itself refuted, §5) to unlock
`uniform_normalization`, which would reduce the whole problem to exhibiting one
normalising sequence.

---

## 30. `sorting` — `theories/Constructions/Stratification.v`

Left `Admitted.` with a machine-checked refutation and an accepted verbatim
`Check`. The culprit is the **(PAIR)** rule: `typing_pair` concludes
`G |- pair e f (Sigma x:t.u) : Sigma x:t.u` **without ever requiring
`Sigma x:t.u` to be well formed**, while the only rules that can type a `sigma`
are `typing_sigma` (which needs `G, x:t |- u : s`) and `typing_conv`.

Combined with `typing_equivalence := env -> relation term` being completely
arbitrary, pick an `R` nonempty only at `[]`. Then
`[] |- pair (fun b:bool => tt) tt (Sigma (bool->bool). x) : Sigma (bool->bool). x`
is derivable, while that sigma type is untypeable: in
`[decl_var (pi boolean boolean)]` the relation is empty, so cumulativity maps
pi-types only to pi-types and `bound 0` never receives a sort.

## 31–32. `beta_lift` and `typing_inst` — `theories/Constructions/TypeSystem.v`

Both left `Admitted.` with machine-checked refutations and accepted verbatim
`Check`s.

* **`beta_lift`** — pulling a beta redex out of an evaluation context is a
  commuting conversion, and that breaks dependent typing.
  `[] |- ((fun X:ISet => fun y:X => y) bool) tt : bool` holds, but the lifted
  `(fun X:ISet => (fun y:X => y) tt) bool` requires `tt : X` with `X` still
  abstract. The refutation uses `context_lift_simpl1/2`, which is legitimate
  and unavoidable: `context_lift` is an `Axiom` and those equations are its
  entire specification, so this is genuine falsity rather than
  underdetermination.
* **`typing_inst`** — `R` need not be stable under substitution, and the
  intended instance `conv` is not either (cf. §25, the `conv_inst`
  refutation). With `R g x y := g = [decl_var iset] /\ x = boolean /\ y = bound 0`:
  `[x:ISet] |- tt : x` holds and `subst_cons (bool->bool) ids` is a valid
  substitution into `[]`, but `[] |- tt : bool->bool` is underivable.

### Taint: `weakening`

`weakening` in the same file is already `Qed.` but is derived from the
now-refuted `typing_inst`, so it is false by the same argument. Its proof needs
redoing and its statement re-checking.

## 33. `cast1` — `theories/Constructions/Normalization.v:128` is DEAD CODE

Sits inside the block comment opened at line 42. `Check @cast1.` reports the
name does not exist. Not resurrected. This is the 26th dead admit found.

---

# Part IV — an inconsistent axiom set

## 34. `Lambda/Control.v`'s CBN (and CBV) section axioms are contradictory

`theories/Lambda/Control.v:512` now proves, as a live lemma:

```coq
Local Lemma cbn_cps_A_is_inconsistent: False.
```

`Axiom cbn_cps_A: forall T, cbn_cps A (@cbn_A T)` quantifies `T` **outside**
the `cbn_cps` application, while `cbn_A` places `T` in its type annotations.
Together with the proven `PlotkinCBN.cbn_cps_is_a_function`, that yields
`@cbn_A void = @cbn_A (bound 0)`, hence `False`. `Axiom cbn_cps_C` has the
identical defect, and so do `cbv_cps_A` / `cbv_cps_C`.

`Print Assumptions` on the lemma reports exactly `cbn_cps_A` and `A`.

**Everything in these sections is therefore vacuously derivable.** The
remaining `Admitted.` in the file was deliberately **left admitted** rather
than closed by `exfalso; exact cbn_cps_A_is_inconsistent`, which would have
been a vacuous proof that misleadingly marked the lemma as done. A comment at
the proof records this. Its honest residual goal is
`[bind (jump 1 [0]) [void;void] c == bind (jump 1 [0]) [~~();~~~()] c]`, where
the two sides differ only in type annotations — `cbn_cps` emits the
placeholder `void` while the hand-written `cbn_A` carries real types — and
neither side has an `axiom` redex.

The repair is to restate `cbn_cps_A` / `cbn_cps_C` / `cbv_cps_A` / `cbv_cps_C`
with `T` bound in the right place.

---

## 35–37. Three more unprovable statements

* **`kennedy_not_free_generalized`** and the anonymous `bar` goal —
  `theories/Lambda/Kennedy.v`. Both constrain `Axiom A/B/C/D/X` (`:87-91`),
  declared with **zero** defining properties. Because they are `Axiom`s rather
  than section `Variable`s they cannot be instantiated, so these are unprovable
  but not refutable. Three machine-checked `Qed.` witnesses were added showing
  the generalized statement entails an underivable numeric fact
  (`C 0 0 5 = 6 \/ X 0 0 = 6 \/ D 0 0 5 = 6`), with a falsifying model
  (`A,B,C,D,X := 0`) and a validating one (the intended lifting formulas).
* **`TT_typing_cbv_dcps`** — `theories/DependentCPS.v`. `dcps_dobind` carries
  **no typing premise**, so the application case only ever yields "some type
  for `f`, some type for `e`", never `f : Pi t.u` with `e : t` as
  `TT.typing_app` requires. Not refutable either, since `Axiom PLACEHOLDER` is
  underdetermined. Two models: one where `valid_env (PLACEHOLDER::g)` is never
  derivable, making `dcps_dobind` vacuous and the lemma true; and
  `PLACEHOLDER := TT.decl_var TT.iset`, where ill-typed applications translate
  and the lemma is false.

## 38. The anonymous `dcps` goal — `theories/DependentCPS.v` — is FALSE

`Local Goal exists2 b, dcps [] TT.dependent_example1 b & b = V`.
`dependent_example1` is an abstraction, so `dcps_letfun` forces
`b = bind (jump 1 [0]) [void;void] b0`, never `void`. Left `Admitted.` with a
verbatim `(* REFUTATION *) Local Goal ... -> False.` closed by `Qed.` using
inversion and `discriminate` — no `sigma`, no known-false lemma, and no
property of `PLACEHOLDER`.

---

## 39–40. `term_model_obligation_5` and `_13` — `theories/Constructions/TermModel.v:374, :414`

Both left `Admitted.` with axiom-free machine-checked refutations and accepted
verbatim `Check` ascriptions (`:1044`, `:1064`). `Print Assumptions` on both
refutations reports **no axioms at all**.

Both say *substitution preserves conversion for a well-typed substitution* —
i.e. they are the hoped-for repair of the already-refuted `Conversion.conv_inst`
(§25). **They are not a repair.**

**Root cause.** `TypeSystem.valid_subst_cons_def` places the definition body `e`
both in the target environment as a `G2`-term and in its third premise as a
`G1`-term, so nothing forces `e` and `e[f]` to agree. The delta reduction of the
defined variable is therefore simulated by nothing on the source side.

Counterexample: `D := [X: ISet]`, `G := [X: ISet, Y = X: ISet]`,
`s := (0/Y, bool/X, id)`, proven well-typed as `D |- s : G`. In `G` we have
`0 == 1` by delta, but `0[s] = bound 0` and `1[s] = boolean` — two distinct
normal forms in `D`, with no eta or surjective-pairing escape. The failure lives
in the type layer, so it kills obligation 5 (types) and 13 (terms) alike.

### Also: two more dead admits

The admits at `TermModel.v:709-710` and `:724-727` sit at comment-nesting depth
1 inside the block opened at `:468` and closed at `:729`. Not resurrected.

## 41–42. `dset_model_obligation_7` and `_8` — `theories/Constructions/DSetModel.v:137, :141`

**Unprovable, not false** (Part II category). These are the two congruence laws
of `cwf_tsub`: `A == B -> A[S] == B[S]` and `S == R -> A[S] == A[R]`.

They hit exactly the wall predicted from §22-24: `DSet.v:239`
`Axiom dset_family_equiv` is a bare parameter whose *only* constraints are the
three (themselves admitted, themselves independent) `dset_family_setoid`
obligations — that it be an equivalence relation.

Independence is machine-checked rather than argued. `tsub_cong_ty` and
`tsub_cong_sub` abstract over the reading `E` of the axiom, with two accepted
`Check`s establishing verbatim-ness.

* **Reading A** — `fun G _ _ => True`: an equivalence relation, and it
  **validates** both obligations.
* **Reading B** — `fun G A B => projT1 A = projT1 B \/ dset_code G = FINITE 1`:
  also an equivalence relation, and it **refutes** both. Witnesses: for (7),
  `dset_unit` / `dset_triv NAT` with two constant families; for (8), two `dmap`s
  into `dset_triv NAT` that are `dmap_equiv` but pick different points,
  separated by a non-constant family.

Because `dset_family_equiv` is an `Axiom` rather than a section `Variable`, no
in-Rocq refutation is possible — hence the two-reading independence proof.

`Print Assumptions` on both readings lists only `functional_extensionality_dep`
(plus `Eq_rect_eq` for B, via `FINITE_1_rect`) — **no `dset_family_equiv` and no
admitted obligation**. Getting that required spelling `dfam_subst` out in terms
of the *proven* `dset_model_obligation_4/5/6` rather than defining it as
`cwf_tsub dset_model`, which would otherwise drag obligations 7 and 8 into the
proof term.

**Mathematical takeaway:** obligation (8) forces `dset_family_equiv` to identify
families that agree only up to the setoid equivalence of the base D-set, so the
eventual definition must be setoid-level rather than equality of the underlying
functions.
