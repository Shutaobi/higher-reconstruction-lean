import HigherReconstruction.DiagonalBRTVNativeKoszulFoldGradedMap31

/-! Fold on all actual K-linear homogeneous arrows. In the curved
commutator the h-summands cancel with the actual source degree sign;
the remaining d-summands are the original signed differential. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem foldGradedH_swapDegree31 (p i : ℤ) :
    target (target i (-1)) p = target (target i p) (-1) := by
  simp only [target_eq]
  omega

def foldGradedHCompatible31 {p : ℤ} (g : Homogeneous A.base B.base p) : Prop :=
  ∀ i x, B.action.h (target i p) (g i x) =
    degreeSign (P k I) p • castComponent B.base (foldGradedH_swapDegree31 p i)
      (g (target i (-1)) (A.action.h i x))

theorem foldGradedMap_d31 {p : ℤ} (g : Homogeneous A.base B.base p) :
    (foldTotalD31 B).comp (foldGradedMap31 g) -
      degreeSign (P k I) p • (foldGradedMap31 g).comp (foldTotalD31 A) =
    foldGradedMap31 (delta p g) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalD31 B (foldGradedMap31 g (foldTotalIn31 A i x)) -
      degreeSign (P k I) p • foldGradedMap31 g (foldTotalD31 A (foldTotalIn31 A i x)) =
    foldGradedMap31 (delta p g) (foldTotalIn31 A i x)
  rw [foldGradedMap_on31,foldTotalD_on31,foldTotalD_on31,foldGradedMap_on31,
    foldGradedMap_on31,delta_eval,map_sub,map_smul]
  have e₁ := foldTotalIn_cast31 B (postDegree i p) (B.base.cochain.d (target i p) (g i x))
  have e₂ := foldTotalIn_cast31 B (preDegree i p) (g (i+1) (A.base.cochain.d i x))
  exact (congrArg₂ (· - ·) e₁
    (congrArg (fun y : foldTotalCarrier31 B => degreeSign (P k I) p • y) e₂)).symm

theorem foldGradedMap_h31 {p : ℤ} (g : Homogeneous A.base B.base p)
    (hg : foldGradedHCompatible31 g) :
    (foldTotalH31 B).comp (foldGradedMap31 g) =
      degreeSign (P k I) p • (foldGradedMap31 g).comp (foldTotalH31 A) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalH31 B (foldGradedMap31 g (foldTotalIn31 A i x)) =
    degreeSign (P k I) p • foldGradedMap31 g (foldTotalH31 A (foldTotalIn31 A i x))
  rw [foldGradedMap_on31,foldTotalH_on31,foldTotalH_on31,foldGradedMap_on31]
  have h := congrArg (foldTotalIn31 B (target (target i p) (-1))) (hg i x)
  rw [map_smul] at h
  exact h.trans (congrArg (fun y : foldTotalCarrier31 B => degreeSign (P k I) p • y)
    (foldTotalIn_cast31 B (foldGradedH_swapDegree31 p i) (g (target i (-1)) (A.action.h i x))))

theorem foldGradedMap_curvedDiff31 {p : ℤ} (g : Homogeneous A.base B.base p)
    (hg : foldGradedHCompatible31 g) :
    (foldTotalCurved31 B).comp (foldGradedMap31 g) -
      degreeSign (P k I) p • (foldGradedMap31 g).comp (foldTotalCurved31 A) =
    foldGradedMap31 (delta p g) := by
  rw [foldTotalCurved31,foldTotalCurved31,LinearMap.add_comp,LinearMap.comp_add,smul_add,
    foldGradedMap_h31 g hg]
  calc
    _ = (foldTotalD31 B).comp (foldGradedMap31 g) -
        degreeSign (P k I) p • (foldGradedMap31 g).comp (foldTotalD31 A) := by abel
    _ = _ := foldGradedMap_d31 g

#print axioms foldGradedMap_d31
#print axioms foldGradedMap_h31
#print axioms foldGradedMap_curvedDiff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
