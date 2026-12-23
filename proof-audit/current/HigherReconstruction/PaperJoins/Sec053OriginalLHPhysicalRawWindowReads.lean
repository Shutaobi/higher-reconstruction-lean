import HigherReconstruction.PaperJoins.Sec053OriginalLHPhysicalWindowTaylor
import HigherReconstruction.PaperJoins.Sec053OriginalLHBinaryPhysicalDefect

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHArityCone HHPrimitive
open PeifferLinear PeifferBridge
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

private theorem physicalForwardZeroRead53 (a : Λ) :
    (wordsEdge W).f.alg ((unwrap (balanced W)).symm (a,0)) =
      (originalFullWindowProjection53 W).alg (W.i a) := by
  change Windows.alg W.cutModel (Windows.signedInternal W)
    (algebraEquiv W ((unwrap (balanced W)).symm (a,0))) = _
  rw [Windows.alg_apply, even_odd]
  change Windows.even W.cutModel (Windows.signedInternal W) (W.fromWords.even a) +
    Windows.odd W.cutModel (Windows.signedInternal W) (W.cutBalanced 0) = _
  rw [map_zero,map_zero,add_zero]
  rfl

private theorem physicalForwardOddRead53 (v : W.words.U) :
    (wordsEdge W).f.alg ((unwrap (balanced W)).symm (0,W.words.π v)) =
      (originalFullWindowProjection53 W).alg (W.in1 v) := by
  change Windows.alg W.cutModel (Windows.signedInternal W)
    (algebraEquiv W ((unwrap (balanced W)).symm (0,W.words.π v))) = _
  rw [Windows.alg_apply, even_odd]
  change Windows.even W.cutModel (Windows.signedInternal W) (W.fromWords.even 0) +
    Windows.odd W.cutModel (Windows.signedInternal W) (W.cutBalanced (W.words.π v)) = _
  rw [map_zero,map_zero,zero_add]
  have ringRead : W.cutBalanced (W.words.π v) =
      W.cutModel.fragment.π (W.fromWords.odd v) := rfl
  rw [ringRead,Windows.odd_π]
  rfl

private theorem backOfForwardPhysical53 (z : Total (balanced W)) :
    (originalPhysicalWindowInverse53 W).alg ((wordsEdge W).f.alg z) = z :=
  (AlgEquiv.ofBijective (wordsEdge W).f.alg (wordsEdge_bij W)).symm_apply_apply z

/-- Actual coefficient read of any even representative, not only its H⁰ class. -/
theorem originalPhysicalWindowEvenRaw53 (x : W.Q) (hx : x ∈ W.piece 0) :
    unwrap (balanced W) ((originalPhysicalWindowInverse53 W).alg
      ((originalFullWindowProjection53 W).alg x)) = (originalEvenRead53 W x,0) := by
  obtain ⟨a,ha⟩ := W.onto0 ⟨x,hx⟩
  change W.i a = x at ha
  rw [← ha, ← physicalForwardZeroRead53 W a, backOfForwardPhysical53,
    LinearEquiv.apply_symm_apply]
  have h : originalEvenRead53 W (W.i a) = a :=
    W.eval_i (AlgHom.id k Λ) 0 (mul_zero _) (zero_mul _) a
  rw [h]

/-- Actual π(out1 x), even when dx is nonzero. This is the chain-level
identification required specifically for the binary Taylor correction. -/
theorem originalPhysicalWindowOddRaw53 (x : W.Q) (hx : x ∈ W.piece 1) :
    unwrap (balanced W) ((originalPhysicalWindowInverse53 W).alg
      ((originalFullWindowProjection53 W).alg x)) = (0,W.words.π (W.out1 x)) := by
  obtain ⟨u,hu⟩ := W.onto1 ⟨x,hx⟩
  change W.in1 u = x at hu
  rw [← hu, ← physicalForwardOddRead53 W u, backOfForwardPhysical53,
    LinearEquiv.apply_symm_apply,W.out1_in1]

#print axioms originalPhysicalWindowEvenRaw53
#print axioms originalPhysicalWindowOddRaw53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end
