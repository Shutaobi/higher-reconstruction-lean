import HigherReconstruction.HR67VdBActualMiddleTensor

/-! The ordered matched-middle coefficient of the true split tensor.
Starting with the given k-linear coefficient tests, project to the
indicated middle mark and prove ℓ-linearity in both arguments. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical TensorProduct

universe u
variable {k I X Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (R : (I → k) →ₐ[k] Module.End k X) (L : (I → k) →ₐ[k] Module.End k Y)
  (j : I) (f : X →ₗ[k] k) (g : Y →ₗ[k] k)

def vdBActualMatchedMiddleBilin :
    letI := vdBSplitActionModule R
    letI := vdBSplitActionModule L
    letI := vdBMiddleEvalModule k j
    X →ₗ[I → k] Y →ₗ[I → k] k := by
  letI : Module (I → k) X := vdBSplitActionModule R
  letI : Module (I → k) Y := vdBSplitActionModule L
  letI : Module (I → k) k := vdBMiddleEvalModule k j
  let e := vdBSplitVertex k j
  refine ⟨⟨fun x => ⟨⟨fun y => f (R e x) * g (L e y), ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro y z
    simp only [map_add, mul_add]
  · intro s y
    change f (R e x) * g (L e (L s y)) = s j * (f (R e x) * g (L e y))
    rw [vdBMiddleCut_afterAction L j s y, map_smul]
    exact mul_left_comm _ _ _
  · intro x z
    apply LinearMap.ext
    intro y
    change f (R e (x + z)) * g (L e y) =
      f (R e x) * g (L e y) + f (R e z) * g (L e y)
    simp only [map_add, add_mul]
  · intro s x
    apply LinearMap.ext
    intro y
    change f (R e (R s x)) * g (L e y) = s j * (f (R e x) * g (L e y))
    rw [vdBMiddleCut_afterAction R j s x, map_smul]
    exact mul_assoc _ _ _

def vdBActualMatchedMiddleRead :
    letI := vdBSplitActionModule R
    letI := vdBSplitActionModule L
    letI := vdBMiddleEvalModule k j
    (X ⊗[I → k] Y) →ₗ[I → k] k := by
  letI : Module (I → k) X := vdBSplitActionModule R
  letI : Module (I → k) Y := vdBSplitActionModule L
  letI : Module (I → k) k := vdBMiddleEvalModule k j
  exact TensorProduct.lift (vdBActualMatchedMiddleBilin R L j f g)

theorem vdBActualMatchedMiddleRead_tmul (x : X) (y : Y) :
    letI := vdBSplitActionModule R
    letI := vdBSplitActionModule L
    vdBActualMatchedMiddleRead R L j f g (x ⊗ₜ[I → k] y) =
      f (R (vdBSplitVertex k j) x) * g (L (vdBSplitVertex k j) y) := by
  letI : Module (I → k) X := vdBSplitActionModule R
  letI : Module (I → k) Y := vdBSplitActionModule L
  letI : Module (I → k) k := vdBMiddleEvalModule k j
  change TensorProduct.lift (vdBActualMatchedMiddleBilin R L j f g) (x ⊗ₜ[I → k] y) = _
  rw [TensorProduct.lift.tmul]
  all_goals rfl

theorem vdBActualMatchedMiddleRead_cut (x : X) (y : Y) :
    letI := vdBSplitActionModule R
    letI := vdBSplitActionModule L
    let e := vdBSplitVertex k j
    vdBActualMatchedMiddleRead R L j f g (R e x ⊗ₜ[I → k] L e y) =
      f (R e x) * g (L e y) := by
  letI : Module (I → k) X := vdBSplitActionModule R
  letI : Module (I → k) Y := vdBSplitActionModule L
  let e := vdBSplitVertex k j
  change vdBActualMatchedMiddleRead R L j f g (R e x ⊗ₜ[I → k] L e y) =
    f (R e x) * g (L e y)
  rw [vdBActualMatchedMiddleRead_tmul, vdBMiddleMarkActs_onMark R j j x,
    vdBMiddleMarkActs_onMark L j j y]
  simp [e]

#print axioms vdBActualMatchedMiddleRead_tmul
#print axioms vdBActualMatchedMiddleRead_cut
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
