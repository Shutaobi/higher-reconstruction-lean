import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedRows21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualContractionCore21

/-! Normalize the exact unary coefficient maps of the selected native
SDR. In particular H² and the two zero compositions use C.hh, C.ph and
C.hi on the literal indexed Hom; neither a new choice of H nor an
assumed normalized tensor contraction appears here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHCohomologyInclusionUnary_at21 (i j : Slot.{0}) (n : ℤ)
    (x : S.space i j n) :
    selectedLHCohomologyInclusionUnary21 S C (S.row i j n x) =
      encode S i j n (C.inc i j n x) := by
  have e : (selectedLHCohomologyInclusionUnary21 S C).comp (storeRow S i j n) =
      (linear S i j n).comp (C.inc i j n) := by
    apply (S.basis i j n).ext
    intro a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, storeRow_val, linear_apply,
      ShiftRows.row, Module.Basis.repr_self, Finsupp.embDomain_single,
      selectedLHCohomologyInclusionUnary21, unary_single]
    rfl
  simpa only [LinearMap.comp_apply, storeRow_val, linear_apply] using LinearMap.congr_fun e x

theorem selectedLHNativeUnaryIP21 :
    (selectedLHCohomologyInclusionUnary21 S C).comp (selectedUnitSDRUnary21 S C) =
      unary (selectedLHProjectorRows21 S C) := by
  apply HHBarMap.ext_letter
  intro a
  rcases a with ⟨⟨i,j⟩,n,a⟩
  change selectedLHCohomologyInclusionUnary21 S C
      (selectedUnitSDRUnary21 S C (Finsupp.single (pos S i j n a) 1)) =
    unary (selectedLHProjectorRows21 S C) (Finsupp.single (pos S i j n a) 1)
  rw [← encode_atom, selectedUnitSDRUnary_at21,
    selectedLHCohomologyInclusionUnary_at21, selectedLHProjectorUnary_at21]

theorem selectedLHNativeUnaryPH21 :
    (selectedUnitSDRUnary21 S C).comp (unary (selectedLHHomotopyRows21 S C)) = 0 := by
  apply HHBarMap.ext_letter
  intro a
  rcases a with ⟨⟨i,j⟩,n,a⟩
  obtain ⟨m,hm⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,(sub_add_cancel n 1).symm⟩
  subst n
  change selectedUnitSDRUnary21 S C
    (unary (selectedLHHomotopyRows21 S C) (Finsupp.single (pos S i j (m+1) a) 1)) = 0
  rw [← encode_atom, selectedLHHomotopyUnary_at21, selectedUnitSDRUnary_at21,
    C.ph, ← storeRow_val, map_zero]

theorem selectedLHNativeUnaryHI21 :
    (unary (selectedLHHomotopyRows21 S C)).comp (selectedLHCohomologyInclusionUnary21 S C) = 0 := by
  apply HHBarMap.ext_letter
  intro a
  rcases a with ⟨⟨j,i⟩,n,a⟩
  obtain ⟨m,hm⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,(sub_add_cancel n 1).symm⟩
  subst n
  have e : S.row i j (m+1) (S.basis i j (m+1) a) =
      Finsupp.single (S.place i j (m+1) a) 1 := by
    rw [ShiftRows.row, Module.Basis.repr_self, Finsupp.embDomain_single]
  change unary (selectedLHHomotopyRows21 S C)
    (selectedLHCohomologyInclusionUnary21 S C (Finsupp.single (S.place i j (m+1) a) 1)) = 0
  rw [← e, selectedLHCohomologyInclusionUnary_at21, selectedLHHomotopyUnary_at21,
    C.hi, ← linear_apply, map_zero]

theorem selectedLHNativeUnaryHH21 :
    (unary (selectedLHHomotopyRows21 S C)).comp (unary (selectedLHHomotopyRows21 S C)) = 0 := by
  apply HHBarMap.ext_letter
  intro a
  rcases a with ⟨⟨i,j⟩,n,a⟩
  obtain ⟨m,hm⟩ : ∃ m : ℤ, n = m+1+1 := ⟨n-2,by omega⟩
  subst n
  change unary (selectedLHHomotopyRows21 S C) (unary (selectedLHHomotopyRows21 S C)
    (Finsupp.single (pos S i j (m+1+1) a) 1)) = 0
  rw [← encode_atom, selectedLHHomotopyUnary_at21 S C i j (m+1),
    selectedLHHomotopyUnary_at21 S C i j m, C.hh, ← linear_apply, map_zero]

#print axioms selectedLHCohomologyInclusionUnary_at21
#print axioms selectedLHNativeUnaryIP21
#print axioms selectedLHNativeUnaryPH21
#print axioms selectedLHNativeUnaryHI21
#print axioms selectedLHNativeUnaryHH21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
