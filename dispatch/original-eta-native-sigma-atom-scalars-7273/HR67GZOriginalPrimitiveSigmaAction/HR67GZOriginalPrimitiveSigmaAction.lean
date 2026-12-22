import HigherReconstruction.HR67GZOriginalPrimitiveRightCoeff
import HigherReconstruction.HR67GZOriginalNativeVertexScalarSection
import HigherReconstruction.HR67VdBSplitVertexIdempotents
import HigherReconstruction.GZJetPathBilin
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! The split separability tensor used in VdB's time formula, acting on
the actual native coefficient product through its existing vertex
section. In particular e_i ⊗ e_j means the same two exterior masks,
not multiplication by a relabelled scalar or a chosen comparison F. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg Literal
open scoped Classical BigOperators TensorProduct

universe u
variable {k I J : Type u} [Field k] [Fintype I] (q : GradedQuiver I J)

def vdBOriginalNativeScalarCoeffs : (I → k) →ₗ[k] (q.Path → k) :=
  (chart (k:=k) (q:=q)).values.toLinearMap.comp (originalNativeVertexScalarSection q)

theorem vdBOriginalNativeScalarCoeffs_mark (i : I) :
    vdBOriginalNativeScalarCoeffs q (vdBSplitVertex k i) = Literal.atom (q:=q) i [] := by
  funext p
  change chart.values (originalNativeVertexScalarSection q (vdBSplitVertex k i)) p = _
  rw [originalNativeVertexScalarSection_coeff]
  by_cases h : p.arrows = []
  · by_cases hi : p.start = i
    · rw [if_pos h]
      change (Pi.single i (1 : k) : I → k) p.start =
        (if p.start = i ∧ p.arrows = [] then 1 else 0)
      rw [if_pos ⟨hi,h⟩, hi, Pi.single_eq_same]
    · simp [Literal.atom, vdBSplitVertex, h, hi]
  · simp [Literal.atom, h]

def vdBOriginalNativeSigmaBilin (x : q.Path → k) :
    (I → k) →ₗ[k] (I → k) →ₗ[k] (q.Path → k) where
  toFun s := (coeffMultiply (vdBOriginalNativeScalarCoeffs q s)).comp
    ((coeffMultiply x).comp (vdBOriginalNativeScalarCoeffs q))
  map_add' s t := by
    apply LinearMap.ext
    intro v
    let S := vdBOriginalNativeScalarCoeffs (k:=k) q
    change coeffMultiply (S (s+t)) (coeffMultiply x (S v)) =
      coeffMultiply (S s) (coeffMultiply x (S v)) + coeffMultiply (S t) (coeffMultiply x (S v))
    rw [map_add S]
    exact LinearMap.congr_fun (map_add (coeffMultiply (k:=k) (q:=q)) (S s) (S t)) _
  map_smul' c s := by
    apply LinearMap.ext
    intro v
    let S := vdBOriginalNativeScalarCoeffs (k:=k) q
    change coeffMultiply (S (c • s)) (coeffMultiply x (S v)) =
      c • coeffMultiply (S s) (coeffMultiply x (S v))
    rw [map_smul S]
    exact LinearMap.congr_fun (map_smul (coeffMultiply (k:=k) (q:=q)) c (S s)) _

def vdBOriginalNativeSigmaAction (x : q.Path → k) :
    ((I → k) ⊗[k] (I → k)) →ₗ[k] (q.Path → k) :=
  TensorProduct.lift (vdBOriginalNativeSigmaBilin q x)

def vdBOriginalSplitSigma : (I → k) ⊗[k] (I → k) :=
  ∑ i : I, vdBSplitVertex k i ⊗ₜ[k] vdBSplitVertex k i

theorem vdBOriginalNativeSigmaAction_piece (x : q.Path → k) (i j : I) :
    vdBOriginalNativeSigmaAction q x (vdBSplitVertex k i ⊗ₜ[k] vdBSplitVertex k j) =
      prod (Literal.atom (q:=q) i []) (prod x (Literal.atom j [])) := by
  rw [vdBOriginalNativeSigmaAction, TensorProduct.lift.tmul]
  change prod (vdBOriginalNativeScalarCoeffs q (vdBSplitVertex k i))
    (prod x (vdBOriginalNativeScalarCoeffs q (vdBSplitVertex k j))) = _
  rw [vdBOriginalNativeScalarCoeffs_mark, vdBOriginalNativeScalarCoeffs_mark]

theorem vdBOriginalNativeSigmaAction_piece_coeff (x : q.Path → k) (i j : I) (p : q.Path) :
    vdBOriginalNativeSigmaAction q x (vdBSplitVertex k i ⊗ₜ[k] vdBSplitVertex k j) p =
      if p.start = i ∧ finish q p.start p.arrows = j then x p else 0 := by
  rw [vdBOriginalNativeSigmaAction_piece, originalCoefficientVertex_between]

theorem vdBOriginalNativeSigmaAction_sum (x : q.Path → k) :
    vdBOriginalNativeSigmaAction q x (vdBOriginalSplitSigma (k:=k) (I:=I)) =
      ∑ i : I, prod (Literal.atom (q:=q) i []) (prod x (Literal.atom i [])) := by
  rw [vdBOriginalSplitSigma, map_sum]
  exact Finset.sum_congr rfl (fun i _ => vdBOriginalNativeSigmaAction_piece q x i i)

#print axioms vdBOriginalNativeScalarCoeffs_mark
#print axioms vdBOriginalNativeSigmaAction_piece
#print axioms vdBOriginalNativeSigmaAction_piece_coeff
#print axioms vdBOriginalNativeSigmaAction_sum
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
