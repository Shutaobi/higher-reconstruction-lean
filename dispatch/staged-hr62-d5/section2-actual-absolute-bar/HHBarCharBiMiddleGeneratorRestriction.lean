import HigherReconstruction.HHBarCharBiLengthComplexes
import HigherReconstruction.HHBarCharBiTopCellDifferential

/-! Restriction to the actual free generators: insert precisely the
original strict unit at both outside positions of the exact top slice.
The generator embedding is a chain map into that same top slice. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap DiagonalTower

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g) (E : StrictUnit D)

def frameActualMiddleAt (n : ℕ) (q : ℤ) :
    (actualMiddleComplex D n).X q →ₗ[k] (actualTopLengthComplex D n).X q :=
  LinearMap.codRestrict (actualTopLengthPiece k g n q)
    ((unitFrame E).comp (actualMiddlePiece k g n q).subtype) (by
      intro w
      have h : lengthPick (n+2) (unitFrame E w.val) = unitFrame E w.val := by
        rw [lengthPick_unitFrame D E,lengthPick_fixed w.property.1]
      exact ⟨h ▸ lengthPick_supported (n+2) (unitFrame E w.val),
        (unitFrame_grade E w.property.2).2⟩)

theorem frameActualMiddleAt_val (n : ℕ) (q : ℤ) (w : (actualMiddleComplex D n).X q) :
    (frameActualMiddleAt D E n q w).val = unitFrame E w.val := rfl

def actualMiddleGeneratorChain (n : ℕ) :
    Chain (actualMiddleComplex D n) (actualTopLengthComplex D n) where
  app := frameActualMiddleAt D E n
  comm q w := by
    apply Subtype.ext
    simp only [actualTopLengthComplex_d_val,frameActualMiddleAt_val,actualMiddleComplex_d_val]
    have hw : w.val ∈ upperWords k A n :=
      supported_imp (P := fun w : List A => w.length=n) w.property.1 (fun _ h => le_of_eq h)
    simpa only [unitFrame_apply,E.theta,E.closed,map_zero,zero_mul,mul_zero,zero_add,add_zero]
      using lengthPick_bd_cell_top D n E.e E.e hw

def restrictToActualMiddle {T : Type*} [AddCommGroup T] [Module k T]
    (n : ℕ) (q : ℤ) (F : (actualTopLengthComplex D n).X q →ₗ[k] T) :
    (actualMiddleComplex D n).X q →ₗ[k] T :=
  F.comp ((actualMiddleGeneratorChain D E n).app q)

theorem restrictToActualMiddle_apply {T : Type*} [AddCommGroup T] [Module k T]
    (n : ℕ) (q : ℤ) (F : (actualTopLengthComplex D n).X q →ₗ[k] T)
    (w : (actualMiddleComplex D n).X q) :
    restrictToActualMiddle D E n q F w = F (frameActualMiddleAt D E n q w) := rfl

#print axioms frameActualMiddleAt_val
#print axioms actualMiddleGeneratorChain
#print axioms restrictToActualMiddle_apply
end HigherReconstruction.Characteristic.DiagonalBar
