import Lake
open Lake DSL

package «dex-verity» where
  version := v!"0.1.0"

-- Verity, plain upstream main.
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"7e960d04ee6468b3ff853d9eae554e5f79971e25"

@[default_target]
lean_lib «Dex» where
  globs := #[.andSubmodules `Dex]

/-- Emits Yul + ABI for the DEX contracts: `lake exe dex-compile OUT_DIR`. -/
lean_exe «dex-compile» where
  root := `DexCompile
  supportInterpreter := true
