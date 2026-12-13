# Operational L and HOD in Lean

This project formalizes the relational-power construction with actual
Quine--Rosser pairs, actual `ZFSet` objects, and actual ordinal recursions.
The reference classes are defined independently using finite first-order
formulas. They are not defined to be the operational classes.

**Status: both concrete comparisons are complete and kernel checked.**
The original relational hierarchy has class union exactly the independently
defined constructible universe L. The ambient-rank, ordinal-seeded naming
variation yields OD, and its hereditary class and actual hereditary-stage
union are exactly HOD. No model, reflection, graph-definability, stage-coverage,
or collection hypotheses remain in the final endpoints.

## Independent verification

See [AUDIT.md](AUDIT.md) for the five checker results, the seven semantic
audits, replay instructions and sandbox limitation. The archive contains the
three exports, so replaying the locks requires only the Lean 4.36 Linux
distribution and standard shell utilities. The new syntactic theorem covers
the conservative addition of operational names to the reference language.

## Reproduce the check

The project pins **Lean 4.36.0** and mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (mathlib v4.36.0).
Install Lean through Elan, extract this archive, and run from the project folder:

```bash
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
```

The first command downloads mathlib's compiled cache. Building all dependencies
from source is also possible. The project sources and its pinned dependency
manifest are included; downloaded toolchains and compiled caches are omitted.

The following command also regenerates exports and replays the five locks. It defaults to nested sandboxing. See AUDIT.md for the workspace-only mode used here.

```bash
bash scripts/check.sh
```

On Windows PowerShell, use the three `lake` commands above, followed by
`python scripts/audit_sources.py` if Python is available.

`Audit.lean` prints both axiom dependencies and theorem types. The types matter:
a theorem with explicit mathematical hypotheses proves an implication. Its
hypotheses are not discharged merely because `#print axioms` reports only the
standard Lean axioms.

## The actual original hierarchy

`ConcreteZF/QuineRosser.lean` defines the finite-ordinal shift, two disjoint
tagging functions, the actual set-valued pair, and both decoders. It proves
injectivity and the fact that every set has a unique pair decomposition.
`SetOperations.lean` defines all the actual relation operations using these
pairs and proves their exact membership laws.

`StageClosure.RelGenerated` is an inductive finite-generation predicate with
exactly the original seeds and closure rules. In particular:

- Singleton seeds are supplied only for elements of the initial argument X.
- Union is the unary set operation applied to an already generated object.
- There is no rule for unions of arbitrary externally selected subfamilies.
- The singleton-image rule retains its output-subset guard. The pair-relation
  condition holds automatically for this total Quine--Rosser pair coding.

`ConcreteZF/Hierarchy.lean` constructs the set `relationalHull qrOps X` and
proves that its members are exactly the finitely generated objects. It then
constructs the actual ordinal recursion

\[
R_0=\varnothing,\qquad R_{\alpha+1}=r\mathcal P(R_\alpha),\qquad
R_\lambda=\bigcup_{\alpha<\lambda}R_\alpha.
\]

The definition does not add an extra union with the preceding stage.
Cumulativity is proved from the original rules: if x belongs to X, unary union
of its seeded singleton generates x; the domain of the seeded diagonal
generates X itself.

`ConcreteZF/OperationalInstance.lean` instantiates all the previous abstract
operation, coding, and hierarchy interfaces. Its transitivity,
almost-universality, and ten explicit Gödel-operation closures have no
set-theory-interface hypotheses.

## The independent constructible hierarchy

`ConcreteZF/Constructible.lean` defines `Def A` as an actual set of the subsets
of A defined over `(A, membership)` by finite first-order formulas with finite
parameter tuples from A. The universe `Constructible` is the union of the
independent recursion

\[
L_0=\varnothing,\qquad L_{\alpha+1}=\operatorname{Def}(L_\alpha),\qquad
L_\lambda=\bigcup_{\alpha<\lambda}L_\alpha.
\]

The concrete development proves transitivity, cumulativity, all ordinal
inclusions, constructibility of omega, and preservation of constructibility
by the actual Quine--Rosser coding and every original relational operation.
`ConstructibleClosure.lean` packages the exact original finite-generation
preservation theorem. Collecting all outputs into one set is handled
separately from proving that each individual output is constructible.

The reflection, Separation, Replacement, relative Power Set, and ordinal
containment theorems are proved for both classes. `TransitiveZFClass` spells
out the axioms, including both schemes over the independently defined finite
formula syntax; it is not an unspecified predicate named `isInnerModel`.

`RecursionInClass.lean` proves a generic preservation theorem for actual
ordinal recursions from an absolute first-order graph for the successor
operation. The proof simultaneously constructs each stage and the actual
set-valued history up to that stage. At a limit, Replacement collects only
strictly earlier histories, avoiding circular use of the current history.

The unconditional L endpoints in `ConcreteZF/LComparison.lean`, in namespace
`OperationalUniverses.ConcreteZF`, are:

```lean
relationalUniverse_eq_constructible
exists_R_iff_constructible
R_stage_constructible
L_stage_relational
```

In particular, the membership theorem states exactly

\[
(\exists\alpha,\ x\in R_\alpha)\iff x\in L.
\]

Both directions are proved by constructing entire stages inside the other
class. For the forward direction, finite traces define the exact original
relational hull inside L. For the reverse direction, finite traces of atomic,
Boolean, and existential truth-set operations define the actual Def operation
inside the relational class. Parameter sections give exactly the independently
defined first-order subsets. The history-recursion theorem then supplies the
whole stages, including their limit-stage histories.

## The complete operational OD/HOD construction

The HOD variation uses actual ambient rank domains. For each nonzero limit
ordinal theta, start with these set objects:

1. The empty set and the domain object V_theta.
2. Its membership relation and the two original projection relations.
3. The singletons of ordinal parameters belonging to V_theta.

Close under the seven operations: intersection, relative difference,
Cartesian product, domain, converse, left-to-right composition, and unary
union. `NamedOD` is the union of these local generated families.

`OD` is defined independently: a set has a unique first-order definition in
the whole `ZFSet` universe from a finite tuple of actual von Neumann ordinals.
`HOD` requires this property of the set itself and everything reachable by a
finite chain of membership. Thus the hereditary definition includes the
starting set, as in the usual transitive closure of its singleton.

The complete comparison theorems in `ConcreteZF/HOD.lean` are:

```lean
namedOD_eq_OD
namedHOD_eq_HOD
mem_HStage_iff
exists_HStage_iff_HOD
```

The file's namespace is `OperationalUniverses.ConcreteZF`. These endpoints
have no reflection, rank-coverage, coding-law, soundness, or model assumptions.

The proof constructs actual rank domains, proves their rank and pairing
closure properties, supplies finite first-order graphs for the actual rank
generator and pair coding, and proves the required ambient reflection theorem
by bounding witnesses and taking an omega-chain limit. Finite formula
compilation then constructs the named singleton, and unary union extracts
the uniquely defined set.

The actual hereditary hierarchy is defined using operational `NamedOD`:

\[
H_0=\varnothing,\quad
H_{\alpha+1}=\{x\subseteq H_\alpha:\operatorname{NamedOD}(x)\},\quad
H_\lambda=\bigcup_{\alpha<\lambda}H_\alpha.
\]

The checked stage theorem is

\[
x\in H_\alpha\iff x\in V_\alpha\ \wedge\ x\in\mathrm{HOD}.
\]

Consequently its class union is HOD. The ambient-rank domains and the
restriction to ordinal parameter seeds are part of this modification.

## The original triple-permutation issue

The abstract core `OperationalUniverses/Relations.lean` proves literal
identities of sets of coded triples, with the question's left-associated
convention. Composition is left-to-right. If p and q are the original
projections over X, the checked direct swap construction is

\[
K=(p;p^{-1})\cap(S;q^{-1}),\qquad S'=K^{-1};q.
\]

It avoids a pairing-closure assumption on X. The core also checks the
enlarged-domain projection repair and the other adjacent permutation.
The separate formula compiler uses right-nested tuples with an end marker;
that internal encoding is explicitly distinguished from the original triples.

## Verification and source organization

`OperationalUniverses/` contains the reusable abstract algebra, syntax,
compilation, and hereditary arguments. `ConcreteZF/` supplies the actual
set objects and discharges their concrete hypotheses. Earlier conditional
assembly theorems remain available as general lemmas; they are not substituted
for the concrete endpoints.

`verification/` contains the recorded build, exact compiler version, source
scan, and axiom/signature report. The source scan rejects `sorry`, `admit`,
custom `axiom` declarations, and the listed proof escape mechanisms outside
comments and strings. `SHA256SUMS.txt` identifies the shipped files.

The standard Lean foundational axioms used are `propext`, `Classical.choice`,
and `Quot.sound`. Mathlib's `Classical.allZFSetDefinable` is only a quotient
lifting device for arbitrary meta-level functions; it is never treated as
first-order definability. Every first-order definability claim here has an
explicit finite formula and a proved semantics theorem.

## References and provenance

The proof files are original developments against the pinned mathlib version.
No source from the separately inspected constructible-universe repository is
imported or vendored.

- Thomas Jech, *Set Theory*, chapter 13: Gödel operations, constructibility,
  the inner-model criterion, and ordinal definability.
  <https://liutianren.com/discrete/ref/Logic%20and%20Set%20Theory/Jech%20-%20Set%20Theory.pdf>
- Randall Holmes, *Elementary Set Theory with a Universal Set*, chapter 6.
  <https://randall-holmes.github.io/head.pdf>
- Gabriel Goldberg and Farmer Schlutzenberg, *Periodicity in the cumulative
  hierarchy*, section 3.2, for Quine--Rosser coding.
  <https://ems.press/content/serial-article-files/31395>
- Pinned mathlib sources:
  <https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC>
