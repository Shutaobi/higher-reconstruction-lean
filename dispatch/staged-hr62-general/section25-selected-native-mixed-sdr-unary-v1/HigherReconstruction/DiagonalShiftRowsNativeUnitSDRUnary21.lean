import HigherReconstruction.LYNamed

/-! The actual unary initialization for the selected mixed transfer.
Use the supplied native SDR's own projection in every original raw Hom
block, and then the same Finsupp coordinates as `ObjectLH`. This does
not supply the higher Taylor rows. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T) (C : UnitSDR S)

def selectedUnitSDRUnary21 : Letters k (Letter S) →ₗ[k] Letters k S.labels.Label :=
  unary (fun
    | [a] => S.row a.1.1 a.1.2 a.2.1
        (C.proj a.1.1 a.1.2 a.2.1 (B S a.1.1 a.1.2 a.2.1 a.2.2))
    | _ => 0)

theorem selectedUnitSDRUnary_at21 (i j : Slot.{0}) (n : ℤ)
    (x : (Ch S i j).X n) :
    selectedUnitSDRUnary21 S C (encode S i j n x) =
      S.row i j n (C.proj i j n x) := by
  have eq : (selectedUnitSDRUnary21 S C).comp (linear S i j n) =
      (storeRow S i j n).comp (C.proj i j n) := by
    apply (B S i j n).ext
    intro a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, linear_apply, encode_atom,
      selectedUnitSDRUnary21, unary_single, storeRow_val]
    rfl
  simpa only [LinearMap.comp_apply, linear_apply, storeRow_val] using
    LinearMap.congr_fun eq x

theorem selectedUnitSDRUnary_negRaw21 (a : Letter S) :
    selectedUnitSDRUnary21 S C ((-(raw S)) [a]) = 0 := by
  rcases a with ⟨⟨i,j⟩,n,a⟩
  change selectedUnitSDRUnary21 S C
    (-encode S i j (n+1) ((Ch S i j).d n (B S i j n a))) = 0
  rw [map_neg, selectedUnitSDRUnary_at21, C.pd, ← storeRow_val, map_zero, neg_zero]

theorem selectedUnitSDRUnary_originalQuotient21 (i j : Slot.{0}) (n : ℤ)
    (z : cycles (Ch S i j) n) :
    selectedUnitSDRUnary21 S C (encode S i j n z.val) =
      S.row i j n (DiagonalClasses.cls (Ch S i j) n z) := by
  rw [selectedUnitSDRUnary_at21, C.quotient]

#print axioms selectedUnitSDRUnary21
#print axioms selectedUnitSDRUnary_at21
#print axioms selectedUnitSDRUnary_negRaw21
#print axioms selectedUnitSDRUnary_originalQuotient21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
