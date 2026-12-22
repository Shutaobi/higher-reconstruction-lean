import HigherReconstruction.HHBarCharBiLengthComplexes

/-! Arbitrary linear target values extend uniquely from the literal
words of the actual fixed-length, fixed-degree top slice. This is the
slotwise extension mechanism; compatibility with the B-enveloping
actions is a separate assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ}

def actualTopWordIndexSet (g : A → ℤ) (n : ℕ) (q : ℤ) : Set (FreeMonoid A) :=
  exactLengthIndices A (n+2) ∩ {w | degree g (FreeMonoid.toList w) = q-2}

private def actualTopAsSupported (n : ℕ) (q : ℤ) :
    ↥(actualTopLengthPiece k g n q) ≃ₗ[k] ↥(Finsupp.supported k k (actualTopWordIndexSet g n q)) where
  toFun x := ⟨x.val,(Finsupp.mem_supported k _).mpr fun _ hi =>
    ⟨(Finsupp.mem_supported k _).mp x.property.1 hi,
      (Finsupp.mem_supported k _).mp x.property.2 hi⟩⟩
  invFun x := ⟨x.val,⟨
    (Finsupp.mem_supported k _).mpr fun _ hi => ((Finsupp.mem_supported k _).mp x.property hi).1,
    (Finsupp.mem_supported k _).mpr fun _ hi => ((Finsupp.mem_supported k _).mp x.property hi).2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def actualTopWordCoordinates (n : ℕ) (q : ℤ) :
    ↥(actualTopLengthPiece k g n q) ≃ₗ[k] (↥(actualTopWordIndexSet g n q) →₀ k) :=
  (actualTopAsSupported n q).trans (Finsupp.supportedEquivFinsupp (R := k) (actualTopWordIndexSet g n q))

def actualTopBasisWord {n : ℕ} {q : ℤ} (i : actualTopWordIndexSet g n q) :
    ↥(actualTopLengthPiece k g n q) :=
  (actualTopWordCoordinates n q).symm (Finsupp.single i 1)

theorem actualTopBasisWord_val {n : ℕ} {q : ℤ} (i : actualTopWordIndexSet g n q) :
    (actualTopBasisWord i : actualTopLengthPiece k g n q).val = Finsupp.single i.val 1 :=
  Finsupp.supportedEquivFinsupp_symm_single (R := k) _ i 1

variable {T : Type*} [AddCommGroup T] [Module k T]

def extendActualTopWordValues {n : ℕ} {q : ℤ} (a : actualTopWordIndexSet g n q → T) :
    ↥(actualTopLengthPiece k g n q) →ₗ[k] T :=
  (Finsupp.linearCombination k a).comp (actualTopWordCoordinates n q).toLinearMap

theorem extendActualTopWordValues_basis {n : ℕ} {q : ℤ}
    (a : actualTopWordIndexSet g n q → T) (i : actualTopWordIndexSet g n q) :
    extendActualTopWordValues (k:=k) a (actualTopBasisWord (k:=k) i) = a i := calc
  _ = Finsupp.linearCombination k a (Finsupp.single i 1) :=
    congrArg (Finsupp.linearCombination k a) ((actualTopWordCoordinates (k:=k) (g:=g) n q).apply_symm_apply _)
  _ = _ := (Finsupp.linearCombination_single (v:=a) k (1 : k) i).trans (one_smul k _)

theorem actualTopWordValues_ext {n : ℕ} {q : ℤ}
    {F G : ↥(actualTopLengthPiece k g n q) →ₗ[k] T}
    (h : ∀ i : actualTopWordIndexSet g n q, F (actualTopBasisWord i) = G (actualTopBasisWord i)) : F = G := by
  let E := actualTopWordCoordinates (k:=k) (g:=g) n q
  have e : F.comp E.symm.toLinearMap = G.comp E.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro i r
    have hri : (Finsupp.single i r : (↥(actualTopWordIndexSet g n q) →₀ k)) =
        r • Finsupp.single i 1 := by
      classical
      ext j
      by_cases hj : j=i <;> simp [hj]
    rw [hri,map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply]
    exact congrArg (fun z : T => r • z) (h i)
  apply LinearMap.ext
  intro x
  calc
    _ = F (E.symm (E x)) := congrArg F (E.symm_apply_apply x).symm
    _ = G (E.symm (E x)) := LinearMap.congr_fun e (E x)
    _ = _ := congrArg G (E.symm_apply_apply x)

#print axioms actualTopBasisWord_val
#print axioms extendActualTopWordValues_basis
#print axioms actualTopWordValues_ext
end HigherReconstruction.Characteristic.DiagonalBar
