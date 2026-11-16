import Lake
open Lake DSL

package «dex-verity» where
  version := v!"0.1.0"

-- Verity with the mab-xyz fork fixes (composite returns, ECM checks, real
-- keccak256/CREATE2 semantics and copyBytes in the EDSL, Contracts.ProofKit, ...).
require verity from git
  "https://github.com/mab-xyz/verity.git"@"135c5adca3b27efe80aa99fe4b3964a6859e1515"

@[default_target]
lean_lib «Dex» where
  globs := #[.andSubmodules `Dex]

/-- Emits Yul + ABI for the DEX contracts: `lake exe dex-compile OUT_DIR`. -/
lean_exe «dex-compile» where
  root := `DexCompile
  supportInterpreter := true
