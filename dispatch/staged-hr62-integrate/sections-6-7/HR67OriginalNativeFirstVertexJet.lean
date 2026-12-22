import HigherReconstruction.GZJetPathBilin
import HigherReconstruction.GZLiteralRing

/-! The literal vertex, supported on its one empty word, survives
degree-zero projection unchanged and gives its literal first-length jet.
This uses the original native vertex, not just its augmentation read. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable (k : Type u) {I J : Type u} [Field k] (q : GradedQuiver I J)

theorem originalNativeVertex_homogeneous_zero (i : I) :
    homogeneous 0 (chart.values (vertex (k:=k) (q:=q) i)) := by
  intro p hp
  rw [vertex, LinearEquiv.apply_symm_apply]
  exact if_neg (fun h : p.start = i ∧ p.arrows = [] =>
    hp (show degree I J q p = 0 by unfold degree; rw [h.2]; rfl))

def originalNativeZeroVertexCoeffs (i : I) : ZeroArray k q :=
  degreeProjection 0 (chart.values (vertex (k:=k) (q:=q) i))

theorem originalNativeZeroVertexCoeffs_extend (i : I) :
    extendLinear 0 (originalNativeZeroVertexCoeffs k q i) =
      chart.values (vertex (k:=k) (q:=q) i) :=
  extend_project 0 (originalNativeVertex_homogeneous_zero k q i)

theorem originalNativeZeroVertexCoeffs_coeff (i : I) (p : PathDegree q 0) :
    originalNativeZeroVertexCoeffs k q i p =
      if p.val.start = i ∧ p.val.arrows = [] then 1 else 0 := by
  change chart.values (vertex (k:=k) (q:=q) i) p.val = _
  rw [vertex, LinearEquiv.apply_symm_apply]

def originalNativeFirstVertexJet (i : I) : JetQuotient.Jet (pathLength (q:=q)) k 1 :=
  JetQuotient.cut (pathLength (q:=q)) 1 (originalNativeZeroVertexCoeffs k q i)

theorem originalNativeFirstVertexJet_coeff (i : I) (p : JetQuotient.Short (pathLength (q:=q)) 1) :
    originalNativeFirstVertexJet k q i p =
      if p.val.val.start = i ∧ p.val.val.arrows = [] then 1 else 0 :=
  originalNativeZeroVertexCoeffs_coeff k q i p.val

#print axioms originalNativeZeroVertexCoeffs_extend
#print axioms originalNativeZeroVertexCoeffs_coeff
#print axioms originalNativeFirstVertexJet_coeff
end HigherReconstruction.PCDual.GZ.Literal
