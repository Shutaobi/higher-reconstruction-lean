import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedRows21

/-! Read the actual transfer coefficients back in the original selected
Hom block. The placement is S.place (stored with the two endpoint
indices reversed), not the unrelated conic Grid basis. These are the
specific candidate m,f of ObjectLH; their two unary requirements already
follow before constructing the higher chain and strict-unit proofs. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

def selectedLHActualReadCohomologyRow21 (i j : Slot.{0}) (n : ℤ) :
    Letters k S.labels.Label →ₗ[k] S.space i j n :=
  (S.basis i j n).repr.symm.toLinearMap.comp
    (Finsupp.lcomapDomain (S.place i j n) (S.place i j n).injective)

theorem selectedLHActualReadCohomologyRow_row21 (i j : Slot.{0}) (n : ℤ) (x : S.space i j n) :
    selectedLHActualReadCohomologyRow21 S i j n (S.row i j n x) = x := by
  rw [← storeRow_val]
  have e := Finsupp.leftInverse_lcomapDomain_mapDomain (R:=k) (M:=k)
    (S.place i j n) (S.place i j n).injective ((S.basis i j n).repr x)
  exact (congrArg (S.basis i j n).repr.symm e).trans ((S.basis i j n).repr.symm_apply_apply x)

theorem selectedLHActualReadCohomologyRow_reconstruct21 {i j : Slot.{0}} {n : ℤ}
    {z : Letters k S.labels.Label}
    (t : ∀ a ∈ z.support,
      (S.matrixIncidence.source a = i ∧ S.matrixIncidence.target a = j) ∧ S.labels.degree a = n-1) :
    S.row i j n (selectedLHActualReadCohomologyRow21 S i j n z) = z := by
  have range (a : S.labels.Label)
      (e : (S.matrixIncidence.source a = i ∧ S.matrixIncidence.target a = j) ∧
        S.labels.degree a = n-1) : a ∈ Set.range (S.place i j n) := by
    rcases a with ⟨⟨y,x⟩,m,b⟩
    obtain ⟨⟨hx,hy⟩,hm⟩ := e
    change x = i at hx
    change y = j at hy
    change m-1 = n-1 at hm
    have e : m = n := by omega
    subst x
    subst y
    subst m
    exact ⟨b,rfl⟩
  rw [← storeRow_val]
  simp only [storeRow, selectedLHActualReadCohomologyRow21, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Finsupp.lmapDomain_apply]
  ext a
  by_cases h : a ∈ Set.range (S.place i j n)
  · obtain ⟨b,rfl⟩ := h
    exact Finsupp.mapDomain_apply (S.place i j n).injective _ b
  · rw [Finsupp.mapDomain_notin_range _ _ h]
    exact (Finsupp.notMem_support_iff.mp (fun e => h (range a (t a e)))).symm

def selectedLHActualProjectFeed21 : ProjectRows S :=
  fun w i j _ _ => selectedLHActualReadCohomologyRow21 S i j (degree (g S) w+0+1)
    (selectedLHProjectionTaylor21 S C w)

def selectedLHActualOperationFeed21 : MixedRows S :=
  fun w i j _ _ => selectedLHActualReadCohomologyRow21 S i j (degree S.labels.degree w+1+1)
    (selectedLHOperationTaylor21 S C w)

theorem selectedLHActualProjectFeed_single21 (i j : Slot.{0}) (n : ℤ) (a : IX S i j n) :
    HEq (selectedLHActualProjectFeed21 S C [pos S i j n a] i j (.cons rfl rfl (.nil _)) (by simp))
      (C.proj i j n (B S i j n a)) := by
  change HEq
    (selectedLHActualReadCohomologyRow21 S i j (degree (g S) [pos S i j n a]+0+1)
      (selectedLHProjectionTaylor21 S C [pos S i j n a])) (C.proj i j n (B S i j n a))
  rw [selectedLHProjectionTaylor_single21]
  have e : degree (g S) [pos S i j n a]+0+1 = n := by simp [degree, g, pos]
  have row (m : ℤ) (h : m = n) (x : S.space i j n) :
      HEq (selectedLHActualReadCohomologyRow21 S i j m (S.row i j n x)) x := by
    subst m
    exact heq_of_eq (selectedLHActualReadCohomologyRow_row21 S i j n x)
  exact row _ e _

theorem selectedLHActualOperationFeed_singleZero21 (a : S.labels.Label) (i j : Slot.{0})
    (p : S.matrixIncidence.Path i j [a]) (ne : ([a] : List S.labels.Label) ≠ []) :
    selectedLHActualOperationFeed21 S C [a] i j p ne = 0 := by
  change selectedLHActualReadCohomologyRow21 S i j (degree S.labels.degree [a]+1+1)
    (selectedLHOperationTaylor21 S C [a]) = 0
  rw [selectedLHOperationTaylor_single21, map_zero]

#print axioms selectedLHActualReadCohomologyRow_row21
#print axioms selectedLHActualReadCohomologyRow_reconstruct21
#print axioms selectedLHActualProjectFeed_single21
#print axioms selectedLHActualOperationFeed_singleZero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
