import HigherReconstruction.HHBarCharBiLengthSlice

/-! The differential actually induced on the fixed-length quotient of
the two-ended bar. Reading via the same top projection commutes with
taking the differential, and the induced differential squares to zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

theorem upperWords_bd_previous {n : ℕ} {x : V k A} (hx : x ∈ upperWords k A (n+1)) :
    bd D x ∈ upperWords k A (n+1) := by
  rw [bd_apply]
  exact (upperWords k A (n+1)).sub_mem
    (supported_imp (upperWords_letter (D.project x)) (fun _ h => h.trans (by omega)))
    (upperWords_b D hx)

def actualTopLengthD (n : ℕ) : Module.End k ↥(exactLengthWords k A (n+2)) :=
  (lengthRead (n+2)).comp ((bd D).comp (exactLengthWords k A (n+2)).subtype)

theorem actualTopLengthD_val (n : ℕ) (x : exactLengthWords k A (n+2)) :
    (actualTopLengthD D n x).val = lengthPick (n+2) (bd D x.val) := rfl

theorem actualTopLengthD_read {n : ℕ} {x : V k A} (hx : x ∈ upperWords k A (n+2)) :
    (actualTopLengthD D n (lengthRead (n+2) x)).val = lengthPick (n+2) (bd D x) := by
  have h := lengthPick_lower_zero (upperWords_bd_previous D (lengthPick_remainder hx))
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact h.symm

theorem actualTopLengthD_sq (n : ℕ) (x : exactLengthWords k A (n+2)) :
    actualTopLengthD D n (actualTopLengthD D n x) = 0 := by
  apply Subtype.ext
  have hx : x.val ∈ upperWords k A (n+2) :=
    supported_imp (P := fun w : List A => w.length = n+2) x.property (fun _ hw => le_of_eq hw)
  change (actualTopLengthD D n (lengthRead (n+2) (bd D x.val))).val = (0 : V k A)
  rw [actualTopLengthD_read D (upperWords_bd D hx),bd_sq,map_zero]

#print axioms upperWords_bd_previous
#print axioms actualTopLengthD_read
#print axioms actualTopLengthD_sq
end HigherReconstruction.Characteristic.DiagonalBar
