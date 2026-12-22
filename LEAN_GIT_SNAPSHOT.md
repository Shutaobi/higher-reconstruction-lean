# Higher Reconstruction Lean source checkpoint

Private working snapshot of the PC WSL project. This is NOT a clean, fully verified release. Historical and staged Lean files are preserved at their existing relative paths. The freeze baseline is migration-full-20261217-zPfwUZyT/ready/source; the root Lake target alone does not cover all staged research endpoints. Lean 4.24.0; pinned Mathlib revision in lake-manifest.json.

Scope: all regular first-party .lean files under the authorized project excluding imports, vendor caches, toolchain, Git metadata, symlink directories and symlink files. Limited source/configuration/verification manifests are included. Build outputs, import symlinks, toolchains, archives, logs, credentials, SSH reconnect notes and compiled objects are excluded. This commit preserves the state for version control; it is not a claim of whole-paper proof coverage or clean reproducibility.

Do not use git add -A. Use explicit reviewed paths for new Lean files and commit proof changes after the actual PC compiler verifies them.
