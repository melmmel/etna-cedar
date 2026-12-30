/-
The Basalt side of the Cedar workload: the generator, the domain and the properties, and the
runner for the Basalt strategies. A package of its own so that the workload's Cedar package needs
no Basalt or Mathlib.
-/
import Lake
open Lake DSL

package «etna-cedar-basalt» where

require «Cedar» from "../cedar-lean"

require basalt from git "https://github.com/hgoldstein95/basalt" @ "08d314691a93f5c749e1bf578cc0b4d1736104d6"

@[default_target] lean_lib BasaltCedar where
  roots := #[`BasaltCedar.InputTypes, `BasaltCedar.InputConstraints,
             `BasaltCedar.Gens, `BasaltCedar.Props, `BasaltCedar.Rescue]
