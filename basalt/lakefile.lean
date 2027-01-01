/-
The Basalt side of the Cedar workload: the generator, the domain and the properties, and the
runner for the Basalt strategies. A package of its own so that the workload's Cedar package needs
no Basalt or Mathlib.
-/
import Lake
open Lake DSL

package «etna-cedar-basalt» where

/-- Whether this is a fuzz build (`lake -Kfuzz=1`, as Basalt's `fuzz-run/build.sh` runs it). The
option is passed on to Cedar and Basalt, whose lakefiles read it: the `Cedar` library is then
instrumented, and Basalt is compiled at `-O1` like the code under test. -/
def fuzz : Bool := (get_config? fuzz).isSome

def fuzzOpts : Lean.NameMap String :=
  if fuzz then ({} : Lean.NameMap String).insert `fuzz "1" else {}

/-- The flags of the workload's own compiled code under a fuzz build: SanitizerCoverage, `-O1` as
in Basalt's own fuzz targets, Basalt's `nat_hook.h` for `--cmp`, and the ignore list
`fuzz-run/build.sh` writes, which leaves the generator code out of libFuzzer's feedback. -/
def fuzzLeancArgs : Array String :=
  if fuzz then
    #["-O1", "-fsanitize=fuzzer-no-link"] ++
      (match run_io (IO.getEnv "BASALT_NAT_HOOK") with
       | some h => #["-include", h] | none => #[]) ++
      (match run_io (IO.getEnv "FUZZ_SANCOV_IGNORELIST") with
       | some f => #[s!"-fsanitize-coverage-ignorelist={f}"] | none => #[])
  else #[]

require «Cedar» from "../cedar-lean" with fuzzOpts

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "2b07cafe303a10f11518c58ab7f6f67503208d73"

require basalt from git "https://github.com/hgoldstein95/basalt" @ "08d314691a93f5c749e1bf578cc0b4d1736104d6"
  with fuzzOpts

@[default_target] lean_lib BasaltCedar where
  roots := #[`BasaltCedar.BytesBackend, `BasaltCedar.InputTypes, `BasaltCedar.InputConstraints,
             `BasaltCedar.Gens, `BasaltCedar.Props, `BasaltCedar.Rescue]
  moreLeancArgs := fuzzLeancArgs

/-- `lake exe etna_basalt Cedar active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna_basalt where
  root := `BasaltCedar.Main

/-- The fuzz executable, `basalt_fuzz`: built only by Basalt's `fuzz-run/build.sh`, which writes
`fuzz-run/obj/link.rsp` (this platform's libFuzzer runtime) and builds with `-Kfuzz`. -/
lean_exe basalt_fuzz where
  root := `BasaltCedar.FuzzMain
  moreLeancArgs := fuzzLeancArgs
  moreLinkArgs := #["@fuzz-run/obj/link.rsp"]

/-- `basalt_plain`: `basalt_fuzz`'s properties under uninstrumented random testing (`basaltPlain`),
and logged random testing (`--backend=record`). Built by `lake build`, outside the fuzz build. -/
lean_exe basalt_plain where
  root := `BasaltCedar.PlainMain
