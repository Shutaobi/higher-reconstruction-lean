import HigherReconstruction.PeifferWindowLabels
import HigherReconstruction.PeifferBarCutEdge

/-! # Literal P₁ of the entire signed h-adjoined dg algebra in balanced coordinates -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

open HHBarMap.DGSide

abbrev full := Windows.dg W.cutModel (Windows.signedInternal W)

abbrev window := (full W).window (-1)

omit [Nontrivial W.words.fragment.H0] in
theorem full_nonpositive : (full W).Nonpositive := fun _ hi => W.signed_pos hi

def windowEdge : COS.Edge (cutDG W) (window W) :=
  Windows.edge W.cutModel (Windows.signedInternal W) (cutChart W)

def wordsEdge : COS.Edge (wordsDG W) (window W) :=
  ⟨(cutEdge W).f.thenMap (windowEdge W).f,
    StrictDG.quasi_comp _ _ (cutEdge W).qi (windowEdge W).qi⟩

theorem wordsEdge_H (i : ℤ) (x : COS.H (wordsDG W) i) :
    (wordsEdge W).equiv i x = (windowEdge W).equiv i ((cutEdge W).equiv i x) :=
  StrictDG.thenMap_H _ _ _ _

theorem wordsEdge_bij : Function.Bijective (wordsEdge W).f.alg :=
  (Windows.alg_bij W.cutModel (Windows.signedInternal W) (cutChart W)).comp (algebraEquiv W).bijective

def windowH0 : COS.H (window W) 0 ≃ₗ[k] W.words.fragment.H0 :=
  (Windows.evenRaw W.cutModel (Windows.signedInternal W)).symm.trans W.h0InWords

omit [Nontrivial W.words.fragment.H0] in
theorem windowH0_raw (z : W.cutModel.rawH 0) :
    windowH0 W (Windows.evenRaw W.cutModel (Windows.signedInternal W) z) = W.h0InWords z := by
  rw [windowH0,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 650000 in
theorem wordsEdge_zero (x : COS.H (wordsDG W) 0) :
    windowH0 W ((wordsEdge W).equiv 0 x) = COS.project (Kernel.algebra (balanced W)) x := by
  have h := Windows.edge_zero W.cutModel (Windows.signedInternal W) (cutChart W)
    ((cutEdge W).equiv 0 x)
  exact (congrArg (windowH0 W) (wordsEdge_H W 0 x)).trans
    ((congrArg W.cutH0.symm (h.trans (cutEdge_zero W x))).trans (W.cutH0.symm_apply_apply _))

def windowHminus : LinearMap.ker (balanced W).bd ≃ₗ[k] COS.H (window W) (-1) :=
  (cutKernel W).trans (Windows.kernel W.cutModel (Windows.signedInternal W))

set_option maxHeartbeats 650000 in
omit [Nontrivial W.words.fragment.H0] in
theorem windowHminus_raw (z : W.cutModel.rawH (-1)) :
    windowHminus W (W.words.fragment.identify (W.hMinusInWords z)) =
      Windows.oddRaw W.cutModel (Windows.signedInternal W) z := by
  have h := (cutKernel_natural W (W.hMinusInWords z)).trans
    (congrArg W.cutModel.fragment.identify (W.cutHminus.apply_symm_apply (W.cutModel.hMinusCoord z)))
  exact (congrArg (Windows.kernel W.cutModel (Windows.signedInternal W)) h).trans
    (congrArg (Windows.oddRaw W.cutModel (Windows.signedInternal W))
      (W.cutModel.kernelCoord.symm_apply_apply z))

theorem wordsEdge_odd (m : LinearMap.ker (balanced W).bd) :
    (wordsEdge W).equiv ((-2:ℤ)+1) (Edges.kernelClass (balanced W) m) = windowHminus W m := by
  rw [wordsEdge_H,cutEdge_odd]
  letI := cut_nontrivial W
  exact Windows.edge_odd W.cutModel (Windows.signedInternal W) (cutKernel W m)

#print axioms wordsEdge_bij
#print axioms wordsEdge_zero
#print axioms wordsEdge_odd
#print axioms windowHminus_raw
end Adjoined
end HigherReconstruction.PeifferBar

