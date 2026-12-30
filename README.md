# cedar-lean: an Etna workload for the Lean model of Cedar

An [Etna](https://github.com/alpaylan/etna-cli) workload built from
[cedar-spec](https://github.com/cedar-policy/cedar-spec), the Lean 4 model and proofs of the Cedar
authorization language (in `cedar-lean/`). Each variant puts back one historical bug by applying a
patch to a pinned base commit, and is paired with the properties that detect it. All strategies
are Basalt's: random testing and three kinds of coverage-guided fuzzing.

Two of the variants are also in [cedar-etna](https://github.com/alpaylan/cedar-etna), which tests
the same model with Plausible. Both workloads are named `cedar-lean`, so they cannot be added to
the same Etna experiment.

cedar-spec's own README is kept as [README-cedar-spec.md](./README-cedar-spec.md). cedar-spec is
licensed under Apache 2.0 ([LICENSE](./LICENSE)).

## What is tested

The functions under test are `Cedar.Spec.isAuthorized` and `Cedar.Validation.validate`.

| Variant | Fix commit | Bug | Properties |
|---|---|---|---|
| `decimal_negative_fraction_84fe9c6_1` | [`84fe9c6`](https://github.com/cedar-policy/cedar-spec/commit/84fe9c6d4121f6fcb6b4f032cce0ae08f23ad8d4) | `decimal("-0.5")` is positive | `AuthzModel`, `AuthzCall` |
| `decimal_underscore_accepted_a0c5812_1` | [`a0c5812`](https://github.com/cedar-policy/cedar-spec/commit/a0c5812f171bcf142e43dedf8518d94becb0e11b) | decimal literals with `_` accepted | `AuthzModel`, `AuthzCall`, `ValidateModel`, `ValidateDeclared`, `ValidateTypeCall` |
| `ipaddr_underscore_accepted_682fa85_1` | [`682fa85`](https://github.com/cedar-policy/cedar-spec/commit/682fa8516cf23a914c2b40bba563fd85b4d3c919) | IP addresses with `_` accepted | `AuthzModel`, `AuthzCall`, `AuthzIp`, `ValidateModel`, `ValidateDeclared`, `ValidateTypeCall` |
| `validator_action_ancestor_type_d7ab5ab_1` | [`d7ab5ab`](https://github.com/cedar-policy/cedar-spec/commit/d7ab5abeff0d55f23914b5f2257da8fe3e917002) | `in` with an action type typed as always false | `ValidateImpossibleNeverTrue` |

[BUGS.md](./BUGS.md) and [TASKS.md](./TASKS.md), generated from [etna.toml](./etna.toml), give the
details and the witnesses.

Strategies (Basalt's
[`fuzz-run/README.md`](https://github.com/hgoldstein95/basalt/blob/main/fuzz-run/README.md)):

| Strategy | Basalt backend and flags |
|---|---|
| `basaltRandom` | `--backend=io-cov`: random testing, with coverage counted as the fuzzing backend counts it |
| `basaltFuzz` | `--backend=fuzz`: coverage-guided fuzzing with libFuzzer |
| `basaltFuzzCmp` | `--backend=fuzz --cmp`: fuzzing that plants values from the code's comparisons |
| `basaltHybridCmp` | `--backend=fuzz --hybrid --cmp`: random and fuzzing rounds in turn, with `--cmp` |

## Running with Etna

```sh
etna experiment new my-experiment
cd my-experiment
etna workload add https://github.com/melmmel/etna-cedar.git --ref etna
etna experiment run --tests cedar-lean
etna experiment compare
```

`etna workload add` writes `tests/cedar-lean.json`: the unmutated program and each variant,
with every property × strategy, at 10 trials each. Edit that file to change the trials or the
tasks.

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain, v4.36.0, is
installed from `cedar-lean/lean-toolchain`), git, and a C compiler. Tested on Linux (x86_64).

## Layout

| Path | What it holds |
|---|---|
| `cedar-lean/`, … | cedar-spec, at `base_commit` |
| `patches/` | one patch per variant; applied forward at the repository root, it puts the bug back |
| `basalt/` | a Lake package of its own, which requires Cedar (`../cedar-lean`), Basalt and etna-lean-lib |
| `basalt/BasaltCedar/{InputTypes,InputConstraints,Gens,Props,Rescue}.lean` | the input types, domains, generators and properties |
| `basalt/BasaltCedar/FuzzMain.lean` | `basalt_fuzz`: the properties, run by Basalt's backends |
| `basalt/BasaltCedar/Main.lean` | `etna_basalt`: the runner Etna calls |
| `etna.toml`, `steps.json`, `marauder.toml` | the workload's description, build and run steps, and marauders' Lean settings |

Etna runs `etna_basalt Cedar active <property> <strategy> --seed N`. For each property, the runner
starts `basalt_fuzz` with the strategy's backend and flags, reads its exit code and output, and
prints one JSON line.

## Changes to cedar-spec itself

On top of `base_commit` `cca421e`:

- Lean v4.36.0, by upstream's own next commit
  ([`326d93c`](https://github.com/cedar-policy/cedar-spec/commit/326d93c24490c90607a3e257318e9c6a049c8116),
  "Upgrade to Lean 4.36"): toolchain, batteries and doc-gen4 versions, and proof fixes, with no
  change to the code under test. `Cedar.Spec` and `Cedar.Validation` build, and `CedarUnitTests`
  passes (521 of 521).
- `cedar-lean/lakefile.lean` instruments the `Cedar` library for coverage in a fuzz build only; an
  ordinary build is unchanged.
- `.gitignore` ignores `.marauders/`, where marauders records the active patch.
