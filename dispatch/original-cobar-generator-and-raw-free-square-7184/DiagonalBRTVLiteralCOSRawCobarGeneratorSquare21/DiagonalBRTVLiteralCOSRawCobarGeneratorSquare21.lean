import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitDifferential21

/-! Square zero on the original one-block reader and thus on each raw
free generator. The only bar square used is the old Minimal.full on
the same operation m; arbitrary raw products are a separate step. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}
  (m : Ops k (Sigma J)) (hm : ContactDescent.Small.Minimal (susp J) m)

local notation "d₀" => (rawCobDifferential21 m)
local notation "j₀" => (bareCobOneBlockLinear21 (J:=J) k)
local notation "s₀" => (rawCobSplitOperator21 k J)
local notation "B₀" => (insertionBar (susp J) m)

include hm in
theorem rawCobDifferential_square_oneBlockLinear21 :
    ((d₀).comp d₀).comp j₀ = 0 := by
  calc
    _ = (d₀).comp ((d₀).comp j₀) := LinearMap.comp_assoc _ _ _
    _ = (d₀).comp ((j₀).comp B₀ - s₀) := by rw [rawCobDifferential_oneBlockLinear21]
    _ = ((d₀).comp j₀).comp B₀ - (d₀).comp s₀ := by
      rw [LinearMap.comp_sub,← LinearMap.comp_assoc]
    _ = ((j₀).comp B₀ - s₀).comp B₀ - (d₀).comp s₀ := by
      rw [rawCobDifferential_oneBlockLinear21]
    _ = (j₀).comp ((B₀).comp B₀) - ((d₀).comp s₀ + (s₀).comp B₀) := by
      rw [LinearMap.sub_comp,LinearMap.comp_assoc]
      abel
    _ = 0 := by
      rw [hm.full,LinearMap.comp_zero,rawCobDifferential_split_cancel21 m hm,sub_self]

include hm in
theorem rawCobDifferential_square_block21 (b : NonemptyBlock21 J) :
    d₀ (d₀ (bareBlock21 k b)) = 0 := by
  have h := LinearMap.congr_fun (rawCobDifferential_square_oneBlockLinear21 m hm) (word b.val)
  change d₀ (d₀ (j₀ (word b.val))) = 0 at h
  rw [bareCobOneBlockLinear_word21,bareCobOneBlock21,dif_neg b.property] at h
  exact h

#print axioms rawCobDifferential_square_oneBlockLinear21
#print axioms rawCobDifferential_square_block21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
