import Lake
open Lake DSL

package pcfAlephOmega4 where
  -- Retain whole-file visibility for the existing imports of modular Mathlib files.
  allowNonModules := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib PcfProject where
