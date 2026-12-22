import HigherReconstruction.HHBarCharExponent
/-!
# §2.4: all signed twist coefficients on Hochschild cohomology

In the suspension of HHBarCharDG the inserted letter for d+tW is
−sW.  Each coefficient is the divided power of +ad_W.  We use
no base-change assertion and no comparison of dg categories here.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


theorem gaps_neg (x : Letters k A) (n : ℕ) (w : List A) :
    gaps (-x) n w = (-1:k)^n • gaps x n w := by
  induction n generalizing w with
  | zero => rw [gaps,gaps,pow_zero,one_smul]
  | succ n ih =>
    induction w with
    | nil =>
      rw [gaps,gaps,ih,map_neg,neg_mul,mul_smul_comm,pow_succ',mul_smul,neg_one_smul]
    | cons a w hw =>
      rw [gaps,gaps,ih,hw,map_neg,neg_mul,mul_smul_comm,mul_smul_comm,smul_add,
        pow_succ',mul_smul,neg_one_smul,mul_smul,neg_one_smul]

namespace AlgebraBar
set_option maxHeartbeats 500000

variable (B : AlgebraBar k g) [CharZero k]

def divided (w : B.cycles 0) (z : B.cycles p) (n : ℕ) : B.cycles p :=
  (n.factorial : k)⁻¹ • (⇑(B.chainAd w p))^[n] z

omit [CharZero k] in
theorem divided_mk (w : B.cycles 0) (z : B.cycles p) (n : ℕ) :
    B.cls p (B.divided w z n) = (n.factorial : k)⁻¹ • (⇑(B.ad w p))^[n] (B.cls p z) := by
  rw [divided,map_smul,B.ad_iterate]

theorem divided_all {w : B.cycles 0} {x : Letters k A} (hw : w.val = put g 0 x)
    (z : B.cycles p) (n : ℕ) (v : List A) :
    corestrict ((B.divided w z n).val (word v)) = corestrict (z.val (gaps (-x) n v)) := by
  have hx : Form g 0 w.val := w.property.1
  have h := hx.empty_grade
  rw [hw,put_one] at h
  have hz : Form g p z.val := z.property.1
  have nz : (n.factorial:k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  change corestrict ((n.factorial:k)⁻¹ • (((⇑(B.chainAd w p))^[n] z).val (word v))) = _
  rw [B.chainAd_iterate hw,map_smul,ad_all_gaps h hz,mul_comm,mul_smul,
    inv_smul_smul₀ nz,gaps_neg,map_smul,map_smul]

/-- The constant term after exactly n insertions is a point cycle. -/
theorem divided_empty {w : B.cycles 0} {x : Letters k A} (hw : w.val = put g 0 x)
    (z : B.cycles p) (n : ℕ) :
    (B.empty p (B.divided w z n)).val =
      letter (corestrict (z.val ((-letter x)^n))) := by
  have e := B.divided_all hw z n []
  rw [word_nil,gaps_empty,map_neg] at e
  change (B.divided w z n).val 1 = _
  have h : Form g p (B.divided w z n).val := (B.divided w z n).property.1
  rw [← e,h.empty]

/-- If a comparison computes a coefficient by the indicated Lowen
insertion, its cohomology class must be this divided adjoint. -/
theorem lowen_coefficient {w : B.cycles 0} {x : Letters k A} (hw : w.val = put g 0 x)
    (z : B.cycles p) (n : ℕ) (y : B.pointCycles p)
    (e : y.val = letter (corestrict (z.val ((-letter x)^n)))) :
    B.point p y = B.chi p ((n.factorial : k)⁻¹ • (⇑(B.ad w p))^[n] (B.cls p z)) := by
  rw [← B.divided_mk,chi_mk]
  exact congrArg (B.point p) (Subtype.ext (e.trans (B.divided_empty hw z n).symm))

#print axioms divided_all
#print axioms divided_empty
#print axioms lowen_coefficient
end AlgebraBar
end HigherReconstruction.Characteristic
