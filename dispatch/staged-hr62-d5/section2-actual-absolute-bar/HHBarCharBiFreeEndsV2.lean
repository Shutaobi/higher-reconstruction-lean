import HigherReconstruction.HHBarCharBiUnitFrame

/-! The exact two-ended word carrier before taking a length slice.
This is a linear equivalence on the original unnormalized bar, with the
original endpoint actions visible on simple tensors. It is not yet a
differential or K-projectivity statement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k]

abbrev TwoEndedWordTensor (k A : Type*) [Field k] :=
  L k A ⊗[k] (V k A ⊗[k] L k A)

def splitTwoEnds : V k A →ₗ[k] TwoEndedWordTensor k A :=
  first ((TensorProduct.mk k (L k A) (V k A ⊗[k] L k A)).compl₁₂ LinearMap.id
    (last (TensorProduct.mk k (V k A) (L k A))))

theorem splitTwoEnds_cell (a : L k A) (w : V k A) (b : L k A) :
    splitTwoEnds (letter a * w * letter b) = a ⊗ₜ[k] (w ⊗ₜ[k] b) := by
  rw [mul_assoc,splitTwoEnds,first_letter,LinearMap.compl₁₂_apply,last_letter,LinearMap.id_apply]
  rfl

private def joinInnerLast : V k A ⊗[k] L k A →ₗ[k] V k A :=
  TensorProduct.lift ((LinearMap.mul k (V k A)).compl₁₂ LinearMap.id letter)

def joinTwoEnds : TwoEndedWordTensor k A →ₗ[k] V k A :=
  TensorProduct.lift ((LinearMap.mul k (V k A)).compl₁₂ letter joinInnerLast)

theorem joinTwoEnds_cell (a : L k A) (w : V k A) (b : L k A) :
    joinTwoEnds (a ⊗ₜ[k] (w ⊗ₜ[k] b)) = letter a * w * letter b := by
  rw [joinTwoEnds,TensorProduct.lift.tmul,LinearMap.compl₁₂_apply,joinInnerLast,
    TensorProduct.lift.tmul,LinearMap.compl₁₂_apply,LinearMap.id_apply]
  exact (mul_assoc _ _ _).symm

theorem joinTwoEnds_long (t : TwoEndedWordTensor k A) :
    joinTwoEnds t ∈ AtLeast k A 2 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact (AtLeast k A 2).zero_mem
  | add x y hx hy => rw [map_add]; exact (AtLeast k A 2).add_mem hx hy
  | tmul a v =>
    induction v using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero,map_zero]; exact (AtLeast k A 2).zero_mem
    | add x y hx hy =>
      rw [TensorProduct.tmul_add,map_add]
      exact (AtLeast k A 2).add_mem hx hy
    | tmul w b =>
      rw [joinTwoEnds_cell]
      exact atLeast_mul (atLeast_mul (atLeast_letter _) (atLeast_zero _)) (atLeast_letter _)

theorem splitTwoEnds_join (t : TwoEndedWordTensor k A) :
    splitTwoEnds (joinTwoEnds t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul w b => rw [joinTwoEnds_cell,splitTwoEnds_cell]

theorem joinTwoEnds_split {x : V k A} (hx : x ∈ AtLeast k A 2) :
    joinTwoEnds (splitTwoEnds x) = x := by
  apply on_cells (P := fun z => joinTwoEnds (splitTwoEnds z) = z) x hx
  · simp only [map_zero]
  · intro u v hu hv
    simp only [map_add,hu,hv]
  · intro r w hw
    simp only [map_smul,hw]
  · intro a w b
    rw [splitTwoEnds_cell,joinTwoEnds_cell]

def actualTwoEndedWordEquiv : TwoEndedWordTensor k A ≃ₗ[k] ↥(AtLeast k A 2) where
  toFun t := ⟨joinTwoEnds t,joinTwoEnds_long t⟩
  invFun z := splitTwoEnds z.val
  left_inv := splitTwoEnds_join
  right_inv z := Subtype.ext (joinTwoEnds_split z.property)
  map_add' t s := Subtype.ext (map_add joinTwoEnds t s)
  map_smul' r t := Subtype.ext (map_smul joinTwoEnds r t)

variable {g : A → ℤ} (D : RawDG k g)

theorem joinTwoEnds_left (u a : L k A) (w : V k A) (b : L k A) :
    left D u (joinTwoEnds (a ⊗ₜ[k] (w ⊗ₜ[k] b))) =
      joinTwoEnds (D.mul u a ⊗ₜ[k] (w ⊗ₜ[k] b)) := by
  simp only [joinTwoEnds_cell]
  calc
    _ = left D u (letter a * (w * letter b)) := congrArg (left D u) (mul_assoc _ _ _)
    _ = letter (D.mul u a) * (w * letter b) := left_apply D u a (w * letter b)
    _ = _ := (mul_assoc _ _ _).symm

theorem joinTwoEnds_right (u a : L k A) (w : V k A) (b : L k A) :
    right D (θ g 1 u) (joinTwoEnds (a ⊗ₜ[k] (w ⊗ₜ[k] b))) =
      joinTwoEnds (a ⊗ₜ[k] (w ⊗ₜ[k] D.mul b (θ g 1 u))) := by
  simp only [joinTwoEnds_cell,right_apply]

#print axioms splitTwoEnds_cell
#print axioms joinTwoEnds_cell
#print axioms actualTwoEndedWordEquiv
#print axioms joinTwoEnds_left
#print axioms joinTwoEnds_right
end HigherReconstruction.Characteristic.DiagonalBar
