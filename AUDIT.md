# Operational L and HOD verification

**Five locks passed in workspace mode. Seven semantic audits passed for the comparison and naming-extension theorems described here.** The checker counts come from the supplied logs. The semantic ratings are a review of definitions and checked theorems. These are distinct forms of evidence.

## What was checked

The fixed statement in `audit/SourceChallenge.lean.in` and the proof in `audit/SourceSolution.lean` bind all six original comparison endpoints, both whole-stage results, general syntactic transfer and conservativity, concrete satisfaction and syntactic consistency into `SourceAudit.full`. The challenge alone contains a placeholder, as in the reference Comparator protocol. It is instantiated only in the replay directory. The solution never imports the challenge. Its dependencies are exactly `propext`, `Classical.choice` and `Quot.sound`. The negative control adds a True premise and is expected to fail the statement comparison.

The same solution export was used for every lock. Two builds produced identical SHA-256 hashes for all three exports. See `verification/locks/exports.sha256`. The original ZIP had SHA-256 `77e408a728b6db779aad1e3cb97c84fc44a069e297eb51fec8fe77bc92ee346f`.

## Five locks

| Lock | Result | Evidence in verification/locks |
| --- | --- | --- |
| 1. Comparator, dependency allowlist and default kernel | Pass in workspace mode. Solution exit 0 and changed statement rejected with exit 1. | comparator-solution.log and comparator-negative.log |
| 2. Paranoid kernel | Pass, exit 0 | paranoid.exit |
| 3. con-leche | Pass, 7,066 declarations in verified mode with one worker | con-leche.log |
| 4. con-ron | Pass, 7,066 declarations in verified mode with one worker | con-ron.log |
| 5. NanoDa and Lean4Lean | Both passed with exit 0. Lean4Lean counted 7,067 declarations. | nanoda.exit and lean4lean.log |

**Isolation limit.** The host refused the nested bubblewrap UID mapping before the default kernel could run. The failed launch appears in `sandbox-attempt.log`. The successful replay used the reference repository's workspace-only approach. Comparator warns when its built-in sandbox is disabled. The results establish checker acceptance in this workspace and provide no nested-sandbox attestation. The default script requests Comparator sandboxing for users who have it available.

## Seven semantic audits

| Audit | Result and basis |
| --- | --- |
| S1. Language and binding | Pass. FormulaCompiler uses Fin-indexed variables, explicit assignment extension and restricted quantification. Its compile_correct theorem handles arbitrary assignments. The new logic proves tr_ren and val_ren for capture-free renaming under binders. |
| S2. Axiom and rule fidelity | Pass. StageClosure.RelGenerated retains singleton seeds restricted to the input, unary union and the guarded singleton lift. OriginalRules.derivable_iff_relGenerated checks both directions. The naming signature separately uses ambient limit ranks, structural seeds and ordinal singleton parameters. |
| S3. Schema coverage | Pass. TransitiveZFClass quantifies over formulas of all finite arities with parameter tuples. RelationalReflection and ConstructibleReflection establish Separation and Replacement. The new extension axioms range over every key and variable, including all ordinal-indexed stages. |
| S4. Model integrity | Pass. The two ordinal recursions are independently defined over ZFSet. Both transitive ZF class results and both directions of class inclusion are proved. ComparisonLogic.target_model interprets all reference and operational symbols together in the same membership structure. |
| S5. Induction fidelity | Pass. ClassRecursion.stage_and_history_mem uses well-founded ordinal induction. Zero, successor and limit laws are checked for R, L and the hereditary stages. The new soundness and translation proofs induct on actual derivations. |
| S6. Assumptions and dependencies | Pass. No added hypotheses on the original comparisons. CheckAll.lean checks every theorem constant in the three project libraries against the three-axiom allowlist. Audit.lean separately reports the selected signatures and dependencies. |
| S7. Syntactic consistency | Pass for the operational naming extension. ComparisonLogic.conservative translates derivations in both directions on every old-language formula, including falsum. syntactic_transfer proves equiconsistency for every reference theory. target_model, sound and concrete_consistency supply the concrete model and both nonderivability results. |

### Precise S7 scope

The original ZIP specified class comparisons without a deductive theory. This version adds an explicit classical first-order natural-deduction calculus with equality, membership, unary predicates, implication, falsity and universal quantification. Variables are the only terms. The reference keys name L, OD, HOD, each rank intersection with HOD, and HOD as the comparison for the hereditary union. The expansion retains every base axiom and adds fresh names with the two implications for each comparison. Erasing the fresh names maps those axioms to provable identities. This gives a syntactic proof for arbitrary base theories, independently of model existence.

The concrete base is the full theory of the reference structure, with open formulas universally interpreted. Operational predicates are interpreted by the project's original constructions. The comparison theorems prove that this interpretation satisfies the added axioms. Consistency means that the calculus has no closed derivation of falsity from the theory. This result is about adding operational names. It makes no assertion of a new relative consistency result between independently axiomatized set theories or about the unrelated mereology theories.

## Reproduce

Use the official Lean 4.36.0 Linux distribution with its bundled checkers on PATH. From the package root, first verify the supplied files.

```bash
sha256sum -c SHA256SUMS.txt
mkdir -p .lake/manual
cp verification/locks/exports.sha256 .lake/manual/
(cd exports && bash ../scripts/replay.sh ../.lake/manual)
```

For a full rebuild with the pinned mathlib revision, run `bash scripts/check.sh`. The build here used release sources at the manifest revisions with Lake path overrides for the downloaded packages. The project library build started with empty project output directories. The build log includes nonfatal module, lint and deprecation warnings. The toolchain and compiled dependencies are omitted.

On an isolated host that cannot run nested bubblewrap, the recorded Comparator mode can be reproduced by adding `WORKSPACE_ONLY=1` before `bash` in either command. Use that mode only in a disposable workspace. The manual replay writes its own logs. A full rebuild refreshes the verification directory, so check the shipped hashes first.

## Port review

The port uses Lean and mathlib 4.36.0 together and the native leanexport tool. No checker has been patched. The legacy Ordinal.IsLimit was defined as Order.IsSuccLimit. The new statements use the latter directly. Further changes include updated set coercions, explicit union notation, induction case names, tactic imports, proof elaboration and a complete enumeration of the nine original operations. The file `verification/port.diff` shows the source changes in the 77 original modules. A textual comparison matched 833 theorem and lemma headers after normalizing limit terminology, set coercions and union notation. The fixed challenge includes the original top-level equalities and both whole-stage claims.
