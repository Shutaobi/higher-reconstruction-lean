import HigherReconstruction.HR67VdBChosenLengthOneFrame

/-! Paired basis atoms of the very same finite ingress. The reverse
vector is constructed by pulling the coordinate functional back along
the actual opposite-block perfect pairing; there is no premise that
it already equals a native reverse letter. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient Literal
open scoped Classical

universe u
variable {k A X Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

def vdBChosenOppositeDual (b : Module.Basis A k X) (eta : Y ≃ₗ[k] (X →ₗ[k] k)) (a : A) : Y :=
  eta.symm ((Finsupp.lapply a).comp b.repr.toLinearMap)

theorem vdBChosenOppositeDual_pair (b : Module.Basis A k X)
    (eta : Y ≃ₗ[k] (X →ₗ[k] k)) (a a' : A) :
    eta (vdBChosenOppositeDual b eta a) (b a') = (Finsupp.single a' (1 : k)) a := by
  rw [vdBChosenOppositeDual, LinearEquiv.apply_symm_apply]
  change b.repr (b a') a = (Finsupp.single a' (1 : k)) a
  rw [Module.Basis.repr_self]

section Actual
variable {I : Type u} {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  (b : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

def vdBChosenReverseGeneratorBlock (i j : I) (a : B i j) :
    VdBChosenGeneratorBlocks k W V :=
  (0, (Pi.single i (Pi.single j (vdBChosenOppositeDual (b i j) (eta i j) a)), 0))

theorem vdBChosenNativeReverseGenerator_pair (i j : I) (a a' : B i j) :
    originalNativeLengthOneProjection (PCDual.GZ.gamma (vdBChosenQuiver B))
      (vdBChosenNativeGeneratorMap b eta (vdBChosenReverseGeneratorBlock b eta i j a))
      (PCDual.GZ.reverse ⟨i, j, a'⟩) = (Finsupp.single a' (1 : k)) a := by
  rw [vdBChosenNativeGeneratorMap_reverse]
  change eta i j
    ((Pi.single i (Pi.single j (vdBChosenOppositeDual (b i j) (eta i j) a)) :
        ∀ s t, V s t) i j) (b i j a') = _
  rw [Pi.single_eq_same, Pi.single_eq_same, vdBChosenOppositeDual_pair]

end Actual

#print axioms vdBChosenOppositeDual_pair
#print axioms vdBChosenNativeReverseGenerator_pair
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
