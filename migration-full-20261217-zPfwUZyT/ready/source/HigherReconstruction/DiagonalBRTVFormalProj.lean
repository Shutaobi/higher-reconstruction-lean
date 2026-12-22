import HigherReconstruction.DiagonalBRTVStrict
import HigherReconstruction.DiagonalBRTVFree
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

namespace FiniteMF
variable {f : A}

/-- Equality of both arrows on the ordinary finite projective model,
not merely an equivalence of their cokernels. -/
structure Match (Q : FiniteMF A f) (Y : Probe A (AddMonoidAlgebra.single 1 f)) where
  even : Y.obj.part 0 ≃ₗ[A] Q.E
  odd : Y.obj.part (-1) ≃ₗ[A] Q.O
  left : ∀ x, even (Fold.d₁ Y x) = Q.d₁ (odd x)
  right : ∀ x, odd (Fold.d₀ Y x) = Q.d₀ (even x)

theorem represented {I : Type v} [Fintype I] {F : DiagonalPowerBoxes.R k I}
    (Q : FiniteMF (DiagonalPowerBoxes.R k I) F) :
    ∃ m : Factor (DiagonalPowerBoxes.R k I) F, Nonempty (Q.Match m.realize) := by
  letI : Module.Free (DiagonalPowerBoxes.R k I) Q.E := Plane.projective (M:=Q.E)
  letI : Module.Free (DiagonalPowerBoxes.R k I) Q.O := Plane.projective (M:=Q.O)
  let b := Module.finBasis (DiagonalPowerBoxes.R k I) Q.E
  let c := Module.finBasis (DiagonalPowerBoxes.R k I) Q.O
  exact ⟨Q.framed b c,⟨Q.unpackE b c,Q.unpackO b c,Q.d₁_apply b c,Q.d₀_apply b c⟩⟩

#print axioms represented
end FiniteMF

end Z2
end HigherReconstruction.PointRecovery.Morita
end
