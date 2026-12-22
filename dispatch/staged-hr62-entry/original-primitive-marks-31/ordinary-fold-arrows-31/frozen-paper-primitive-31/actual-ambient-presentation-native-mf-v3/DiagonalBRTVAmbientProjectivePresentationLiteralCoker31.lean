import HigherReconstruction.DiagonalBRTVAmbientProjectivePresentationMF31
import HigherReconstruction.DiagonalBRTVFormalProj
import HigherReconstruction.DiagonalBRTVMatrixReal
import HigherReconstruction.DiagonalBRTVStandard
import Mathlib.LinearAlgebra.Isomorphisms

/-! Read the cokernel of the actually produced original literal
factorization in its native coordinates. The input remains the explicit
length-one ambient presentation, not arbitrary estimated syzygy data. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.AmbientProjectivePresentation31
open Characteristic.Upper DiagonalCurved DiagonalPowerBoxes
universe u v w
variable {A : Type u} [CommRing A] {F : A}
variable {M : Type w} [AddCommGroup M] [Module A M]
variable (s : AmbientProjectivePresentation31 A F M)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400

def ambientCokerEquiv31 : (s.E ⧸ LinearMap.range s.d₁) ≃ₗ[A] M := by
  rw [← s.exactAtE]
  exact LinearMap.quotKerEquivOfSurjective s.augment s.surjective

def nativeRealizedCokerEquiv31 (Q : Factor A F) (m : s.finiteMF31.Match Q.realize) :
    Fold.cok Q.realize ≃ₗ[A] (s.E ⧸ LinearMap.range s.d₁) :=
  Submodule.Quotient.equiv _ _ m.even (by
    erw [← LinearMap.range_comp]
    refine (congrArg LinearMap.range (show
      m.even.toLinearMap.comp (Fold.d₁ Q.realize) = s.d₁.comp m.odd.toLinearMap from
      LinearMap.ext m.left)).trans ?_
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))

def existingNativeLiteralCokerEquiv31 (Q : Factor A F) (m : s.finiteMF31.Match Q.realize) :
    Q.cok ≃ₗ[A] M :=
  let foldCok : (Z2.fold Q.realize).cok ≃ₗ[A] Q.cok := by
    rw [Q.left]
  foldCok.symm.trans ((Z2.equivalentCok Q.realize).symm.trans
    ((s.nativeRealizedCokerEquiv31 Q m).trans s.ambientCokerEquiv31))

theorem representedNativeLiteralCoker31 {k : Type v} [Field k] {I : Type u} [Fintype I]
    {f : R k I} [Module (R k I) M] (T : AmbientProjectivePresentation31 (R k I) f M) :
    ∃ Q : Z2.Label f, Nonempty (Q.down.cok ≃ₗ[R k I] M) := by
  obtain ⟨q,⟨m⟩⟩ := FiniteMF.represented T.finiteMF31
  exact ⟨ULift.up q,⟨T.existingNativeLiteralCokerEquiv31 q m⟩⟩

#print axioms ambientCokerEquiv31
#print axioms nativeRealizedCokerEquiv31
#print axioms existingNativeLiteralCokerEquiv31
#print axioms representedNativeLiteralCoker31
end HigherReconstruction.PointRecovery.Morita.Z2.AmbientProjectivePresentation31
end
