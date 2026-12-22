import HigherReconstruction.PaperJoins.Sec031OriginalCliffordDu31
import HigherReconstruction.PaperJoins.Sec031CliffordDuSignTyped

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCliffordDu31

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarMarked
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

private theorem extDu_product_input31 (P : Palette k I) (x y : Exterior k I) :
    Laurent.du P (x*y) = Laurent.du P x * y + x * Laurent.du P y := by
  simp only [Laurent.du_apply, euler_mul, smul_add, smul_mul_assoc, mul_smul_comm]

private def hbCorr31 {k I : Type} [Field k] (a : Exterior k I) : Exterior k I :=
  (2:k)⁻¹ • (period k (-1) • a)

private theorem corr_add31 {k I : Type} [Field k] (a b : Exterior k I) :
    hbCorr31 (a+b) = hbCorr31 a + hbCorr31 b := by simp only [hbCorr31, smul_add]

private theorem corr_mul_left31 {k I : Type} [Field k] (a b : Exterior k I) :
    hbCorr31 a * b = hbCorr31 (a*b) := by simp only [hbCorr31, smul_mul_assoc]

private theorem corr_mul_right31 {k I : Type} [Field k] (a b : Exterior k I) :
    a * hbCorr31 b = hbCorr31 (a*b) := by simp only [hbCorr31, mul_smul_comm]

private theorem sign_corr31 {k I : Type} [Field k] (a : Exterior k I) :
    KoszulWick.sign (hbCorr31 a) = hbCorr31 (KoszulWick.sign a) := by
  let S : Module.End k (Exterior k I) :=
    (KoszulWick.sign (R := Periodic k)).toLinearMap.restrictScalars k
  let T : Module.End (Periodic k) (Exterior k I) := (KoszulWick.sign (R := Periodic k)).toLinearMap
  calc
    _ = (2:k)⁻¹ • S (period k (-1) • a) := S.map_smul ((2:k)⁻¹) _
    _ = (2:k)⁻¹ • (period k (-1) • T a) :=
      congrArg (fun z : Exterior k I => (2:k)⁻¹ • z) (T.map_smul (period k (-1)) a)
    _ = _ := rfl

private theorem du_period_one31 (P : Palette k I) (a : Exterior k I) :
    Laurent.du P (period k 1 • a) = period k 1 • Laurent.du P a + a := by
  have e : period k (0:ℤ) = (1 : Periodic k) := rfl
  simpa only [Int.cast_one, sub_self, e, one_smul] using Laurent.du_shift P 1 a

private theorem period_corr31 {k I : Type} [Field k] (a : Exterior k I) :
    period k 1 • hbCorr31 a = (2:k)⁻¹ • a := by
  change period k 1 • ((2:k)⁻¹ • (period k (-1) • a)) = _
  calc
    _ = (2:k)⁻¹ • (period k 1 • (period k (-1) • a)) :=
      smul_comm (period k 1) ((2:k)⁻¹) (period k (-1) • a)
    _ = _ := by
      rw [← mul_smul (period k 1) (period k (-1)) a, periods,
        show (1:ℤ)+(-1)=0 by decide, show period k 0 = (1 : Periodic k) by rfl, one_smul]

private theorem product_halves31 {k I : Type} [Field k] [CharZero k] (b d : Exterior k I) :
    period k 1 • (hbCorr31 b * KoszulWick.sign d) +
    period k 1 • (b * KoszulWick.sign (hbCorr31 d)) = b * KoszulWick.sign d := by
  simp only [corr_mul_left31, sign_corr31, corr_mul_right31, period_corr31]
  rw [← add_smul, show (2:k)⁻¹+(2:k)⁻¹=1 by norm_num, one_smul]

theorem even_product_row31 (P : Palette k I) (a b c d : Exterior k I) :
    Laurent.du P (a*c + period k 1 • (b * KoszulWick.sign d)) =
      (Laurent.du P a * c + period k 1 • ((Laurent.du P b + hbCorr31 b) * KoszulWick.sign d)) +
      (a * Laurent.du P c + period k 1 • (b * KoszulWick.sign (Laurent.du P d + hbCorr31 d))) := by
  let t : Exterior k I := Laurent.du P a * c + a * Laurent.du P c +
    (period k 1 • (Laurent.du P b * KoszulWick.sign d) +
     period k 1 • (b * KoszulWick.sign (Laurent.du P d)))
  calc
    _ = t + b * KoszulWick.sign d := by
      dsimp only [t]
      rw [map_add, du_period_one31, extDu_product_input31 P a c,
        extDu_product_input31 P b (KoszulWick.sign d), nativeDu_sign31 P d, smul_add]
      abel
    _ = t + (period k 1 • (hbCorr31 b * KoszulWick.sign d) +
             period k 1 • (b * KoszulWick.sign (hbCorr31 d))) :=
      congrArg (fun z : Exterior k I => t+z) (product_halves31 b d).symm
    _ = _ := by
      dsimp only [t]
      simp only [map_add, add_mul, mul_add, smul_add]
      abel

theorem odd_product_row31 (P : Palette k I) (a b c d : Exterior k I) :
    Laurent.du P (a*d + b * KoszulWick.sign c) + hbCorr31 (a*d + b * KoszulWick.sign c) =
      (Laurent.du P a * d + (Laurent.du P b + hbCorr31 b) * KoszulWick.sign c) +
      (a * (Laurent.du P d + hbCorr31 d) + b * KoszulWick.sign (Laurent.du P c)) := by
  rw [map_add, corr_add31, extDu_product_input31 P a d, extDu_product_input31 P b (KoszulWick.sign c),
    nativeDu_sign31 P c, add_mul, mul_add, corr_mul_left31, corr_mul_right31]
  abel

private theorem leib_fst31 (P : Palette k I) (x : Clifford k I) :
    (originalDu31 P x).fst = Laurent.du P x.fst := by
  simp [originalDu31, fst_mul, base, Q]

private theorem leib_snd31 (P : Palette k I) (x : Clifford k I) :
    (originalDu31 P x).snd = Laurent.du P x.snd + hbCorr31 x.snd := by
  simp [originalDu31, snd_mul, base, Q, hbCorr31]

theorem originalDu31_leibniz (P : Palette k I) (x y : Clifford k I) :
    originalDu31 P (x*y) = originalDu31 P x * y + x * originalDu31 P y := by
  have hf : (originalDu31 P (x*y)).fst = (originalDu31 P x*y + x*originalDu31 P y).fst := by
    simpa only [leib_fst31, leib_snd31, fst_add, fst_mul] using
      (even_product_row31 P x.fst x.snd y.fst y.snd)
  have hs : (originalDu31 P (x*y)).snd = (originalDu31 P x*y + x*originalDu31 P y).snd := by
    simpa only [leib_fst31, leib_snd31, snd_add, snd_mul] using
      (odd_product_row31 P x.fst x.snd y.fst y.snd)
  exact Clifford.ext hf hs

#print axioms even_product_row31
#print axioms odd_product_row31
#print axioms originalDu31_leibniz
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCliffordDu31
end
