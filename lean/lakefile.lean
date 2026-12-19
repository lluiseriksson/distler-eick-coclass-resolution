import Lake
open Lake DSL

package «coclass_resolution» where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «CoclassResolution» where
  roots := #[`CoclassResolution]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
