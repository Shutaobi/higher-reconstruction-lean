import HigherReconstruction.DiagonalSelectedFullContact
import HigherReconstruction.PeifferJetTransferFiniteAffine32

/-! Forward scalar handoff of Theorem 2.1 on the original two split
potentials. The complex residual conclusion remains the precise input;
no new relation between the two period choices is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small Moser.AffineZariski
universe u v w
variable {k k₀ : Type u} {K : Type v} [Field k] [Field k₀] [Field K]
variable {I I' J J' : Type w} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Fintype J']
set_option maxRecDepth 3800

theorem residual_data_from_complex_finiteAffine32 (D : Split k I J) (E : Split k I' J')
    (f : k₀ →+* k) (ι : k₀ →+* K) (q₀ : P k₀ I) (q₁ : P k₀ I')
    (h₀ : MvPowerSeries.map f q₀ = D.potential)
    (h₁ : MvPowerSeries.map f q₁ = E.potential)
    (ch : ChevalleyOpen k) (weak : ContactDescent.FiniteAffineRationalPoints32 k)
    (hc : Fintype.card D.residual = Fintype.card E.residual ∧ D.o.isSome = E.o.isSome ∧
      Contact (MvPowerSeries.map ι (shrinkP k₀ (axes D.y D.w D.o) q₀))
        (MvPowerSeries.map ι (shrinkP k₀ (axes E.y E.w E.o) q₁))) :
    Fintype.card D.residual = Fintype.card E.residual ∧ D.o.isSome = E.o.isSome ∧
      Contact D.h E.h := by
  letI : Algebra k₀ k := f.toAlgebra
  letI : Algebra k₀ K := ι.toAlgebra
  let r₀ := shrinkP k₀ (axes D.y D.w D.o) q₀
  let r₁ := shrinkP k₀ (axes E.y E.w E.o) q₁
  have z := ContactDescent.transfer_finiteAffine32 k₀ k K ch weak hc.1 r₀ r₁ hc.2.2
  have H₀ : MvPowerSeries.map f r₀ = D.h := by
    change MvPowerSeries.map f (shrinkP k₀ (axes D.y D.w D.o) q₀) = D.h
    rw [shrink_change,h₀]
    exact splitF_read _ _ _ _
  have H₁ : MvPowerSeries.map f r₁ = E.h := by
    change MvPowerSeries.map f (shrinkP k₀ (axes E.y E.w E.o) q₁) = E.h
    rw [shrink_change,h₁]
    exact splitF_read _ _ _ _
  change Contact (MvPowerSeries.map f r₀) (MvPowerSeries.map f r₁) at z
  rw [H₀,H₁] at z
  exact ⟨hc.1,hc.2.1,z⟩

#print axioms residual_data_from_complex_finiteAffine32
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
