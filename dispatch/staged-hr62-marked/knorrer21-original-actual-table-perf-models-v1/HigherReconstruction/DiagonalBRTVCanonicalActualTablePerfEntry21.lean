import HigherReconstruction.DiagonalBRTVCanonicalActualTablePerfModels21
import HigherReconstruction.DiagonalKnorrerPerfect

/-! Read the actual original d₁-cokernel label in the genuine
same-table perfect presentation. The comparison uses the selected
Orlov route of the same packet and its proved literal Entry property,
not only existence of some H⁰ model or equal End dimensions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I}
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)

theorem actualCanonicalWholeIdentityPerf_entry_label21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0)
    (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (A : Z2.Factor (P k I) F) :
    (actualCanonicalWholeIdentityPerfModel21 s p a hF sq).yoneda.obj
      ((S₀).coh.atModule (s.entryCok A)) = (S₀).coh.atModule (s.entryCok A) :=
  rfl

theorem actualCanonicalWholeIdentityPerf_entry_carries21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0)
    (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (A : Z2.Factor (P k I) F) (B : PerfModel (ordinary F).model) :
    let r := (p.orlov31 a).forward a
    let h := Hyperbolic.singular_ready hF sq (p.orlov31 a)
    let C := actualCanonicalWholeIdentityPerfModel21 s p a hF sq
    (r.onPerfect h C B).equiv.carries ((S₀).coh.atModule (s.entryCok A)) (B.yoneda.obj (ULift.up A)) := by
  exact Route.onPerfect_tracks ((p.orlov31 a).forward a)
    (Hyperbolic.singular_ready hF sq (p.orlov31 a))
    (actualCanonicalWholeIdentityPerfModel21 s p a hF sq) B ((p.entry31 a) a A)

#print axioms actualCanonicalWholeIdentityPerf_entry_label21
#print axioms actualCanonicalWholeIdentityPerf_entry_carries21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
