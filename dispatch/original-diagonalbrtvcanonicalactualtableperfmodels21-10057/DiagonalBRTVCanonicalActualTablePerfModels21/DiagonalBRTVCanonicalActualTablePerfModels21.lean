import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalKnorrerEligible

/-! The two actual SY tables themselves present perfect modules
once the original Orlov input proves the corresponding readiness.
The embedding is exactly the dg identity, not a new table with an
equivalent H⁰, and generation is representability of each same label. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31

universe u v w

private def readyOriginalTablePerfModel21 {k : Type u} [Field k]
    (C : Category.{u,v,w} k) (h : C.dg.Pretriangulated) : PerfModel C where
  model := C
  yoneda := { obj := _root_.id, arrow := C.dg.identity }
  cones := h.2
  generates x := Table.Span.base x

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I}
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)

def actualCanonicalWholeIdentityPerfModel21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0)
    (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    PerfModel (S₀).model :=
  readyOriginalTablePerfModel21 (S₀).model
    (Hyperbolic.singular_ready hF sq (p.orlov31 a)).1

def actualCanonicalSupportedIdentityPerfModel21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0)
    (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    PerfModel (S₀).supported :=
  readyOriginalTablePerfModel21 (S₀).supported
    (Hyperbolic.supported_ready hF sq (p.orlov31 a)).1

#print axioms actualCanonicalWholeIdentityPerfModel21
#print axioms actualCanonicalSupportedIdentityPerfModel21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
