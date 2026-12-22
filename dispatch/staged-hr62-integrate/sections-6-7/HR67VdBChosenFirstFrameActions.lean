import HigherReconstruction.HR67VdBChosenLengthOneFrame

/-! The two exterior ℓ actions in the same first-layer frame. The
opposite eta block uses the reversed pair of exterior vertices; the
time scalar retains its single vertex on both sides. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg
open scoped Classical

universe u
variable {k I : Type u} [Field k] {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]

def vdBChosenFirstFrameAction (s t : I → k) (x : VdBChosenGeneratorBlocks k W V) :
    VdBChosenGeneratorBlocks k W V :=
  ((fun i j => (s i * t j) • x.1 i j),
    ((fun i j => (s j * t i) • x.2.1 i j), fun i => (s i * t i) * x.2.2 i))

variable (basis : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

theorem vdBChosenFirstLetterArray_both_actions (s t : I → k)
    (x : VdBChosenGeneratorBlocks k W V) (l : Letter I (VdBChosenArrowIndex B)) :
    let q := PCDual.GZ.gamma (vdBChosenQuiver B)
    vdBChosenFirstLetterArray basis eta (vdBChosenFirstFrameAction s t x) l =
      (s (q.src l) * t (q.dst l)) * vdBChosenFirstLetterArray basis eta x l := by
  rcases l with ((a | a) | i)
  · change (basis a.1 a.2.1).repr ((s a.1 * t a.2.1) • x.1 a.1 a.2.1) a.2.2 =
      (s a.1 * t a.2.1) * (basis a.1 a.2.1).repr (x.1 a.1 a.2.1) a.2.2
    exact congrArg (fun z : B a.1 a.2.1 →₀ k => z a.2.2)
      (map_smul (basis a.1 a.2.1).repr (s a.1 * t a.2.1) (x.1 a.1 a.2.1))
  · change eta a.1 a.2.1 ((s a.2.1 * t a.1) • x.2.1 a.1 a.2.1) (basis a.1 a.2.1 a.2.2) =
      (s a.2.1 * t a.1) * eta a.1 a.2.1 (x.2.1 a.1 a.2.1) (basis a.1 a.2.1 a.2.2)
    exact congrArg (fun z : W a.1 a.2.1 →ₗ[k] k => z (basis a.1 a.2.1 a.2.2))
      (map_smul (eta a.1 a.2.1) (s a.2.1 * t a.1) (x.2.1 a.1 a.2.1))
  · rfl

#print axioms vdBChosenFirstLetterArray_both_actions
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
