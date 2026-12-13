# Formal verification status — both comparisons complete

## Verdict

The original relational-power hierarchy has class union exactly the
independently defined constructible universe L. The specified ambient-rank,
ordinal-seeded relational naming construction yields OD, and its hereditary
class and actual hereditary-stage union are exactly HOD.

These are concrete Lean theorems in mathlib's actual `ZFSet` universe, indexed
by actual `Ordinal` objects. Their endpoints have no unproved model,
reflection, pair-coding, graph-definability, rank-coverage, collection,
stage-construction, or comparison hypotheses.

## Exact principal statements

Namespace `OperationalUniverses.ConcreteZF`, with the universe level implicit:

```lean
theorem relationalUniverse_eq_constructible :
    RelationalUniverse = Constructibility.Constructible

theorem exists_R_iff_constructible (x : ZFSet) :
    (∃ α : Ordinal, x ∈ R qrOps α) ↔ Constructibility.Constructible x

theorem namedOD_eq_OD : NamedOD = OD

theorem namedHOD_eq_HOD : NamedHOD = HOD

theorem mem_HStage_iff (α : Ordinal) (x : ZFSet) :
    x ∈ HStage α ↔ x ∈ ConcreteZF.rankDomain α ∧ HOD x

theorem exists_HStage_iff_HOD (x : ZFSet) :
    (∃ α : Ordinal, x ∈ HStage α) ↔ HOD x
```

The displayed `ConcreteZF.rankDomain` is in the root namespace; the source
uses `_root_.ConcreteZF.rankDomain` explicitly.

There are also stronger entire-stage membership theorems:

```lean
R_stage_constructible (α : Ordinal) :
    Constructibility.Constructible (R qrOps α)

L_stage_relational (α : Ordinal) :
    RelationalUniverse (Constructibility.L α)
```

## The reference definitions are independent

`Constructibility.Def A` is an actual set of the subsets of A defined over
`(A, membership)` by genuine finite first-order formulas and finite parameter
tuples from A. `Constructibility.L` is the zero/Def/limit-union recursion.

`OD` means uniquely definable in the whole `ZFSet` universe by a finite
first-order formula with finitely many actual von Neumann ordinal parameters.
`HOD` requires that property of the set itself and every object reached by a
finite membership chain. `Reach.refl` explicitly includes the starting set.

None of these reference predicates is defined to be an operational closure.

## The original operations and hierarchy are preserved

The original hull is the least family given by the inductive generation rules.
Singletons are seeded only for members of the initial set. Union is unary.
There is no arbitrary-subfamily-union constructor. The singleton-image rule
retains its output-subset condition. Every actual set is a Quine--Rosser pair,
as proved by the concrete inverse equations, so the pair-relation condition
is automatically true for this coding.

The actual recursion remains

    R_0 = empty;
    R_(alpha+1) = relationalHull(R_alpha);
    R_limit = union of earlier stages.

No extra union with the preceding stage is inserted. Cumulativity follows
from the original operations, including unary union of a seeded singleton.

## Why the L proof is complete

1. Actual pair coding, relation operations, finite hulls, and both ordinal
   hierarchies are constructed as `ZFSet` objects.
2. The original relational universe is proved transitive, almost universal,
   closed under the displayed operations, and to contain every ordinal.
3. Reflection, Separation, Replacement, internal Power Set, and all other
   explicit ZF axioms are proved for that class and for independent L.
4. A fixed finite first-order trace formula defines the exact original hull.
   Every rule preserves constructibility; Separation collects the whole hull.
5. Finite assignment graphs and truth-operation traces give a fixed finite
   first-order certificate for genuine local formula truth sets. Exact
   parameter sections identify the independent Def operation. Separation
   collects the whole Def(A) set in the relational universe.
6. The actual ordinal recursion theorem simultaneously constructs stages and
   their histories. Its uniqueness proof does not assume stage membership;
   its induction collects only strictly earlier histories before adjoining
   the current value. Applying it in both directions proves the two entire-
   stage membership theorems and hence the class equality.

There is no remaining invocation of an assumed inner-model criterion or
assumed minimality of L in the final comparison.

## Why the HOD proof is complete

Actual V_alpha domains and their first-order graph are constructed. An
independent witness-bounding and omega-limit argument proves ambient finite-
formula reflection into sufficiently large nonzero-limit V_theta. The
verified binary compiler builds the uniquely named singleton using only the
specified seeds and operations; unary union extracts the named set. Explicit
first-order operation graphs prove soundness in the other direction.

The HOD modification uses the actual domain V_theta as an object, its
membership and projection relations, the empty set, and only singleton seeds
for ordinal parameters in that domain. Closure uses intersection, difference,
product, domain, converse, composition, and unary union.

The actual hereditary hierarchy is defined operationally by

    H_0 = empty;
    H_(alpha+1) = {x subset H_alpha | NamedOD x};
    H_limit = union of earlier stages.

Its exact checked stage equation is H_alpha = V_alpha intersect HOD.

## Verification record

The clean build passed for the **77 original proof modules**, both new logic modules and all three library roots.
The source scan passed for **86 Lean source files**, including `Audit.lean`.
The audit file completed with exit code 0 and printed dependencies for
**76 declarations**. Their combined axiom dependencies are exactly the three
standard axioms listed below.

The all-theorem scan checked 1,700 theorem constants in the three project libraries. The fixed challenge template is separate from the proof source scan. See AUDIT.md for its purpose and the exact scope of the new consistency theorem.

The final recorded clean build, source scan, full endpoint types, and kernel
axiom dependencies are under `verification/`. `Audit.lean` prints the principal
concrete statements as well as the earlier reusable conditional interfaces.

The completed endpoints depend only on Lean's standard foundational axioms:

    propext
    Classical.choice
    Quot.sound

The source scan rejects `sorry`, `admit`, custom `axiom` declarations, and
listed proof escape mechanisms outside comments and strings. The axiom report
is separately checked for `sorryAx`. Explicit hypotheses of generic lemmas
are not counted as axioms; all required instances have been supplied by actual
proofs in the concrete endpoints.

Pinned versions:

- Lean: `leanprover/lean4:v4.36.0`
- mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

Recheck from the extracted project directory:

```bash
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
```

Or, once dependencies are available, `bash scripts/check.sh` repeats the
combined source, build, and dependency checks. `SHA256SUMS.txt` records the
shipped source and verification files.
