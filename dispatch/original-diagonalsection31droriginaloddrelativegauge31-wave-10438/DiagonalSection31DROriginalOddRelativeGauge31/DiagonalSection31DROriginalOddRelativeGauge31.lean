import HigherReconstruction.OddRoofOrbitValue
import HigherReconstruction.HHBarSmithParity

/-! The relative gauge of the actual adjusted odd bar map.  Here the
involution is the Laurent period sign, not the bar-degree sign.  Its
inverse is obtained from the local nilpotence of the very same expansion. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open Gauge

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def actualOddPeriodFlip31 : W P ≃ₗ[k] W P where
  toLinearMap := parity (chargeQ : E P → ℤ)
  invFun := parity (chargeQ : E P → ℤ)
  left_inv := HigherReconstruction.Characteristic.Unfold.Smith.twice
    (chargeQ : E P → ℤ)
  right_inv := HigherReconstruction.Characteristic.Unfold.Smith.twice
    (chargeQ : E P → ℤ)

variable [CharZero k]

private theorem gaugeExpandInjective31 (f : Arrays P) (hf : GaugeData P f) :
    Function.Injective (expand f) := by
  intro x y he
  let N : Module.End k (W P) := deviation f
  let L : Module.End k (W P) := -N
  let z : W P := x-y
  have hn : LocallyNilpotent N := nilpotence P hf
  obtain ⟨q,hq⟩ := hn z
  have heq : (1-L : Module.End k (W P)) = expand f := by
    change 1 - (-(expand f - 1)) = expand f
    abel
  have hzero : (1-L) z = 0 := by
    change (1-L) (x-y) = 0
    rw [heq,map_sub,he,sub_self]
  have hL : (L^(q+1)) z = 0 := by
    have hpow : L^(q+1) = (-1:k)^(q+1) • N^(q+1) := by
      rw [← smul_pow]
      simp [L]
    rw [hpow,LinearMap.smul_apply,hq _ (Nat.lt_succ_self q),smul_zero]
  have hgeom : (geometric L (q+1) * (1-L)) z = z := by
    rw [geom_right]
    change z - (L^(q+1)) z = z
    rw [hL,sub_zero]
  rw [Module.End.mul_apply,hzero,map_zero] at hgeom
  exact sub_eq_zero.mp hgeom.symm

def actualOddExpandedGaugeIso31 (f : Arrays P) (hf : GaugeData P f) :
    W P ≃ₗ[k] W P :=
  LinearEquiv.ofBijective (expand f)
    ⟨gaugeExpandInjective31 P f hf,gauge_surj P hf⟩

def actualOddRelativeGauge31 (f : Arrays P) (hf : GaugeData P f) :
    W P ≃ₗ[k] W P :=
  (actualOddPeriodFlip31 P).trans ((actualOddExpandedGaugeIso31 P f hf).trans
    ((actualOddPeriodFlip31 P).trans (actualOddExpandedGaugeIso31 P f hf).symm))

theorem actualOddRelativeGauge_sign_inverse31 (f : Arrays P) (hf : GaugeData P f)
    (x : W P) :
    actualOddPeriodFlip31 P (actualOddRelativeGauge31 P f hf (actualOddPeriodFlip31 P x)) =
      (actualOddRelativeGauge31 P f hf).symm x := by
  let s := actualOddPeriodFlip31 P
  let g := actualOddExpandedGaugeIso31 P f hf
  have hs : s (s x) = x :=
    HigherReconstruction.Characteristic.Unfold.Smith.twice (chargeQ : E P → ℤ) x
  change s (g.symm (s (g (s (s x))))) = s (g.symm (s (g x)))
  rw [hs]

#print axioms actualOddExpandedGaugeIso31
#print axioms actualOddRelativeGauge_sign_inverse31
end HigherReconstruction.OddRoof.Taylor.Prism
end
