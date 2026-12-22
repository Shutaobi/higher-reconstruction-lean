import HigherReconstruction.HHBarCharPrismFace

/-!
Alternating down the diagonals r + n = N. All mixed terms telescope;
no uniqueness of restriction on infinitesimal thickenings is needed.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}

variable {W : Odd D} (z : Relative W p) (E : StrictUnit D)


def alt {M : Type*} [Sub M] (F : ℕ → ℕ → M) : ℕ → ℕ → M
  | 0,n => F 0 n
  | r+1,n => F (r+1) n - alt F r (n+1)

theorem alt_grade (r n : ℕ) :
    letter (alt (primitive z E) r n) ∈ Homogeneous k g (p-1) := by
  induction r generalizing n with
  | zero => exact letter_grade (primitive_grade z E _ _)
  | succ r ih =>
    rw [alt,map_sub]
    exact Submodule.sub_mem _ (letter_grade (primitive_grade z E _ _)) (ih _)

variable [CharZero k]

theorem alt_step (r n : ℕ) : D.d (alt (primitive z E) r (n+1)) =
    koszulSign k (p+1) • alt (sourceTerm z) r (n+1) - shiftedFaces z E r n := by
  induction r generalizing n with
  | zero => rw [alt,alt,step,previous,sub_zero]
  | succ r ih =>
    rw [alt,alt,map_sub,step,previous,ih,smul_sub]
    abel

theorem alt_start (r : ℕ) : D.d (alt (primitive z E) r 0) =
    koszulSign k (p+1) • (alt (sourceTerm z) r 0 - targetTerm z r) := by
  cases r with
  | zero => rw [alt,alt,start,previous,sub_zero]
  | succ r =>
    rw [alt,alt,map_sub,start,previous,alt_step,smul_sub,smul_sub,smul_sub]
    abel

theorem prism_boundary (r : ℕ) :
    D.b ((-koszulSign k (p+1)) • letter (alt (primitive z E) r 0)) =
      letter (alt (sourceTerm z) r 0) - (D.bar.empty p (z.restriction true r)).val := by
  rw [map_smul,on_letter,alt_start,map_smul,neg_smul,smul_neg,neg_neg,smul_smul,sign_square,
    one_smul,map_sub,output_value]
  rfl

#print axioms alt_start
#print axioms prism_boundary
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
