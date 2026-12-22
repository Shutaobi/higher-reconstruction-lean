import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGauge31
import HigherReconstruction.ContactBarPower

/-! At natural times the original period-conjugate path and the original
path cancel on the identical finite word cut.  The outer path uses the
same cut, not a fresh bound after applying the inner path. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

theorem actualOddRelativePathSignNat31 (r m : ℕ) (x : W P)
    (hx : ∀ i : ℕ, r < i →
      (((actualOddRelativeGauge31 P f hf).toLinearMap - 1)^i) x = 0)
    (hsx : ∀ i : ℕ, r < i →
      (((actualOddRelativeGauge31 P f hf).toLinearMap - 1)^i) (actualOddPeriodFlip31 P x) = 0) :
    let s := actualOddPeriodFlip31 P
    let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    s (pathAt N r (m:k) (s (pathAt N r (m:k) x))) = x := by
  let s := actualOddPeriodFlip31 P
  let h := actualOddRelativeGauge31 P f hf
  let H : Module.End k (W P) := h.toLinearMap
  let K : Module.End k (W P) := h.symm.toLinearMap
  let N : Module.End k (W P) := H - 1
  have s2 (y : W P) : s (s y) = y :=
    HigherReconstruction.Characteristic.Unfold.Smith.twice (chargeQ : E P → ℤ) y
  have sH (y : W P) : s (H y) = K (s y) := by
    have e := actualOddRelativeGauge_sign_inverse31 P f hf (s y)
    change s (H (s (s y))) = K (s y) at e
    rw [s2] at e
    exact e
  have sPow (j : ℕ) (y : W P) : s ((H^j) y) = (K^j) (s y) := by
    induction j with
    | zero => simp only [pow_zero,Module.End.one_apply]
    | succ j ih =>
      calc
        _ = s (H ((H^j) y)) := by rw [pow_succ',Module.End.mul_apply]
        _ = K (s ((H^j) y)) := sH _
        _ = K ((K^j) (s y)) := congrArg K ih
        _ = _ := by rw [pow_succ',Module.End.mul_apply]
  have hk : H*K = 1 := by
    apply LinearMap.ext
    intro y
    change h (h.symm y) = y
    exact h.apply_symm_apply y
  have kh : K*H = 1 := by
    apply LinearMap.ext
    intro y
    change h.symm (h y) = y
    exact h.symm_apply_apply y
  have cKH : Commute K H := by
    change K*H = H*K
    rw [kh,hk]
  have cNK : Commute N K := by
    change (H-1)*K = K*(H-1)
    rw [sub_mul,mul_sub,hk,kh,one_mul,mul_one]
  have cancel : K^m * H^m = 1 := by
    rw [← cKH.mul_pow,kh,one_pow]
  have hOne : (1+N : Module.End k (W P)) = H := by
    change 1 + (H-1) = H
    abel
  have cutX : ∀ i : ℕ, r < i → (N^i) x = 0 := hx
  have cutSX : ∀ i : ℕ, r < i → (N^i) (s x) = 0 := hsx
  have cutOuter (i : ℕ) (hi : r < i) : (N^i) (s ((H^m) x)) = 0 := by
    rw [sPow m x]
    change ((N^i) * (K^m)) (s x) = 0
    rw [((cNK.pow_left i).pow_right m).eq,Module.End.mul_apply,cutSX i hi,map_zero]
  have hInner := path_nat_local N r m x cutX
  have hOuter := path_nat_local N r m (s ((H^m) x)) cutOuter
  rw [hOne] at hInner hOuter
  change s (pathAt N r (m:k) (s (pathAt N r (m:k) x))) = x
  rw [hInner,hOuter,sPow m (s ((H^m) x)),s2,← Module.End.mul_apply,cancel,Module.End.one_apply]

#print axioms actualOddRelativePathSignNat31
end HigherReconstruction.OddRoof.Taylor.Prism
end
