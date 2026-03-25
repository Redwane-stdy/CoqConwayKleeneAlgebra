<div align="center">

<img src="https://coq.inria.fr/files/barron_logo.png" alt="Coq Logo" width="120"/>

# Conway & Kleene Algebras — Coq Formalization

Formal machine-checked specification of the algebraic hierarchy underlying
**Kleene algebra**, **Conway semirings**, and **ω-semirings** in the Coq proof assistant.

[![Coq](https://img.shields.io/badge/Coq-proof%20assistant-E36700?style=for-the-badge&logo=coq&logoColor=white)](https://coq.inria.fr/)
[![Language](https://img.shields.io/badge/Language-Gallina%20%2F%20Ltac-informational?style=for-the-badge)](https://coq.inria.fr/doc/v8.18/refman/language/core/index.html)
[![Build](https://img.shields.io/badge/Build-coq__makefile-success?style=for-the-badge)](https://coq.inria.fr/doc/v8.18/refman/practical-tools/utilities.html)

**Authors:** Redwane AIT BRAHIM · Alexandre SIRET

</div>

---

## Why This Project

Regular expressions, finite automata, and loop invariants all share the same algebraic backbone.
By formalizing these structures in Coq we get:

- **Machine-checked proofs** of identities that textbooks state without proof.
- A **reusable abstract base** — any domain (booleans, natural numbers, languages…) that satisfies the axioms inherits all proved lemmas automatically via Coq's instance resolution.
- A foundation for **program verification**: ω-semirings capture infinite iteration, needed to reason about non-terminating or reactive systems.

---

## Algebraic Hierarchy

Each layer adds operations and axioms on top of the previous one.

```
Plus_Monoid   (A, +, 0)      commutative monoid for addition
      │
Mult_Monoid   (A, ×, 1)      monoid for multiplication
      │
SemiRing                     distributivity + zero annihilation
      │
ConwaySemiRing               Kleene star x*  (sum/product axioms)
      │
OmegaSemiRing                omega power x^ω + scalar multiplication
                             over an (A∞, +∞, 0∞) omega-module
```

All structures use Coq **type classes** (`Class`) rather than `Record`.
Instance resolution automatically selects the right algebraic witness in proofs — no explicit passing of structure arguments.

### Notation scope `M_scope`

| Notation | Meaning                                  |
| :------: | ---------------------------------------- |
| `x + y`  | Monoid addition                          |
| `x × y`  | Monoid multiplication                    |
| `x *`    | Kleene star (finite iteration)           |
| `x ⋅ y`  | Scalar multiplication (A acting on A∞)   |
| `x ^ω`   | Omega power (infinite iteration)         |

---

## Proved Lemmas

All lemmas below are fully proved — no `admit`.

| Lemma               | Statement                              | File       |
| ------------------- | -------------------------------------- | ---------- |
| `star_unfold`       | `a* = 1 + a × a*`                      | `Class.v`  |
| `star_parenthesis`  | `a × (b × a)* = (a × b)* × a`         | `Class.v`  |
| `omega_fixpoint`    | `a^ω = a ⋅ a^ω`                        | `Class.v`  |

> `omega_term1/2/3` and `double_loop` are left as `Admitted` — they represent open or in-progress work.

---

## Concrete Instances

Three complete instances validate the full `OmegaSemiRing` hierarchy.

### Booleans — `BoolInstance.v`

| Component        | Value                                    |
| ---------------- | ---------------------------------------- |
| Type             | `bool`                                   |
| Addition / Zero  | `orb` / `false`                          |
| Multiplication / One | `andb` / `true`                      |
| Kleene star `x*` | Always `true`                            |
| Omega `x^ω`      | Identity on booleans                     |
| Scalar mult      | `andb`                                   |

Standard two-valued Boolean algebra. The star is trivially `true` because any non-empty Boolean iteration stays `true`.

### Extended Naturals ℕ∪{∞} — `NatInstance.v`

| Component        | Value                                                             |
| ---------------- | ----------------------------------------------------------------- |
| Type             | `nat_union_inf` — inductive: `Fini n` \| `Infini`               |
| Addition / Zero  | Pointwise, absorbing `Infini` / `Fini 0`                         |
| Multiplication / One | Pointwise, absorbing at 0 / `Fini 1`                        |
| Kleene star `x*` | `(Fini 0)* = Fini 1`, everything else `Infini`                   |
| Omega `x^ω`      | `(Fini 0)^ω = Fini 0`, `(Fini 1)^ω = Fini 1`, else `Infini`    |
| Scalar mult      | `mult_nat_union_inf`                                              |

All arithmetic lemmas (associativity, commutativity, distributivity) are proved **from scratch** on `nat_union_inf` since the standard library only covers `nat`. Custom `Ltac` tactics (`nat_union_simpl`, `nat_union_simpl2`…) automate the case analysis.

### Fuzzy Booleans — `FuzzyInstance.v`

| Component        | Value                                                  |
| ---------------- | ------------------------------------------------------ |
| Type             | `fuzzy_bool` — inductive: `True` \| `Maybe` \| `False` |
| Addition / Zero  | `or_fuzzy` / `False`                                   |
| Multiplication / One | `and_fuzzy` / `True`                               |
| Kleene star `x*` | Always `True`                                          |
| Omega `x^ω`      | `true : bool` if `True`, `false` otherwise             |
| Scalar mult      | `and_scal : fuzzy_bool → bool → bool`                  |

A three-valued logic where `Maybe` propagates uncertainty.
This is a **heterogeneous** instance: the finite semiring lives in `fuzzy_bool` while omega values land in `bool`.

---

## Project Structure

```
CoqConwayKleeneAlgebra/
├── Class.v              Abstract hierarchy + generic lemmas
├── BoolInstance.v       Boolean instance         (OmegaSemiRing ✓)
├── NatInstance.v        ℕ∪{∞} instance           (OmegaSemiRing ✓)
├── FuzzyInstance.v      Fuzzy-boolean instance   (OmegaSemiRing ✓)
├── RegLangInstance.v    Regular language instance (work in progress)
├── SemiModule.v         Alternative bundled-style formulation
├── Brouillon.v          Scratch workspace
├── _CoqProject          Coq file list for coq_makefile
└── Makefile             Generated build file
```

---

## Build & Check the Proofs

**Prerequisite:** [Coq](https://coq.inria.fr/) ≥ 8.x with CoqIDE or `coqc`.

```bash
# Build all .v files
make

# If the Makefile is missing or stale, regenerate it first
make clean
coq_makefile -f _CoqProject -o Makefile
make
```

All files compile with **0 errors**. `Admitted` lemmas emit warnings but do not fail.

**Interactive exploration:** open any `.v` file in CoqIDE (or VS Code with the `vscoq` extension) and step through proofs with `Ctrl+Down` / `Ctrl+Up`.
