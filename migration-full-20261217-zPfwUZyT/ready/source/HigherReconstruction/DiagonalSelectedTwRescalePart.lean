import HigherReconstruction.DiagonalSelectedTwRescaleRoute
import HigherReconstruction.DiagonalBRTVMatrixArrow
/-!
# The complex-level change on the actual odd-to-even presentation
At degree minus one it is the reciprocal scalar. This is exactly
what cancels the factor on the odd-to-even differential.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
    (a : Lift s t)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8000

def onPart (w : Z2.Shape) (n : ℤ) :
    w.part (P k I) n →ₛₗ[a.α.toRingEquiv.toRingHom] w.part (P k J) n where
  toFun x := ⟨fun i => a.coefficient n (x.val i),by
    intro i h
    change a.coefficient n (x.val i) = 0
    rw [x.property i h,map_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    exact map_add (a.coefficient n) (x.val i) (y.val i)
  map_smul' c x := by
    apply Subtype.ext
    funext i
    change a.coefficient n (c * x.val i) = a.α c * a.coefficient n (x.val i)
    rw [scales,scales,map_mul]
    ring

theorem onPart_inv (w : Z2.Shape) (n : ℤ) (x : w.part (P k I) n) :
    a.back.onPart w n (a.onPart w n x) = x := by
  apply Subtype.ext
  funext i
  exact a.back_forward n (x.val i)

theorem onPart_onto (w : Z2.Shape) (n : ℤ) (y : w.part (P k J) n) :
    a.onPart w n (a.back.onPart w n y) = y := by
  apply Subtype.ext
  funext i
  exact a.forward_back n (y.val i)

variable (Q : Factor (P k I) F)

theorem component (x : Q.size.part (P k I) (-1)) :
    (a.factor Q).d₁ (a.onPart Q.size (-1) x) = a.onPart Q.size 0 (Q.d₁ x) := by
  apply Subtype.ext
  funext i
  change ∑ j, a.coefficient 1 (Q.D i j) * a.coefficient (-1) (x.val j) =
    a.coefficient 0 (∑ j, Q.D i j * x.val j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (a.mul_coeff (show (1:ℤ)+(-1)=0 by decide) _ _).symm

theorem actual_range (x : Q.size.part (P k I) 0) :
    a.onPart Q.size 0 x ∈ LinearMap.range (a.factor Q).d₁ ↔ x ∈ LinearMap.range Q.d₁ := by
  constructor
  · rintro ⟨y,e⟩
    let v := a.back.onPart Q.size (-1) y
    have z : a.onPart Q.size (-1) v = y := a.onPart_onto _ _ _
    refine ⟨v,?_⟩
    have c := a.component Q v
    rw [z,e] at c
    exact (Function.LeftInverse.injective (a.onPart_inv _ _) c).symm
  · rintro ⟨y,rfl⟩
    exact ⟨_,a.component Q y⟩

#print axioms onPart
#print axioms onPart_inv
#print axioms onPart_onto
#print axioms component
#print axioms actual_range
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
