import HigherReconstruction.DiagonalBRTVBoundedAcyclicProjectiveCycles31

/-! Split the original differential in each degree. The resulting
contracting homotopy lives on the very same projective bounded complex. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (A : BoundedCoh R)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

structure FoldCycleSplits31 where
  t : ∀ i : ℤ, foldCycles31 A (i+1) →ₗ[R] A.cochain.X i
  ht : ∀ i, (foldToNextCycle31 A i).comp (t i) = LinearMap.id

def foldCycleSplits_actual31 (ha : DiagonalEnriched.Acyclic A.cochain)
    (hA : ∀ i, Module.Projective R (A.cochain.X i)) : FoldCycleSplits31 A := by
  have H (i : ℤ) : ∃ t : foldCycles31 A (i+1) →ₗ[R] A.cochain.X i,
      (foldToNextCycle31 A i).comp t = LinearMap.id := by
    letI := foldCycles_projective31 A ha hA (i+1)
    exact Module.projective_lifting_property (foldToNextCycle31 A i) LinearMap.id
      (foldToNextCycle_surj31 A ha i)
  choose t ht using H
  exact ⟨t,ht⟩

structure FoldIndexContraction31 where
  h : ∀ i : ℤ, A.cochain.X (i+1) →ₗ[R] A.cochain.X i
  law : ∀ i x, A.cochain.d i (h i x) + h (i+1) (A.cochain.d (i+1) x) = x

def foldContraction_of_splits31 (B : FoldCycleSplits31 A) : FoldIndexContraction31 A where
  h i := (B.t i).comp (foldCycleDrop31 A (i+1) (B.t (i+1)) (B.ht (i+1)))
  law i x := by
    have h₁ : A.cochain.d i
        (B.t i (foldCycleDrop31 A (i+1) (B.t (i+1)) (B.ht (i+1)) x)) =
        (foldCycleDrop31 A (i+1) (B.t (i+1)) (B.ht (i+1)) x).val :=
      congrArg Subtype.val (LinearMap.congr_fun (B.ht i) _)
    have h₂ : foldCycleDrop31 A (i+1+1) (B.t (i+1+1)) (B.ht (i+1+1)) (A.cochain.d (i+1) x) =
        foldToNextCycle31 A (i+1) x :=
      LinearMap.congr_fun (foldCycleDrop_retract31 A (i+1+1) (B.t (i+1+1)) (B.ht (i+1+1)))
        (foldToNextCycle31 A (i+1) x)
    change A.cochain.d i (B.t i (foldCycleDrop31 A (i+1) (B.t (i+1)) (B.ht (i+1)) x)) +
      B.t (i+1) (foldCycleDrop31 A (i+1+1) (B.t (i+1+1)) (B.ht (i+1+1)) (A.cochain.d (i+1) x)) = x
    rw [h₁,h₂]
    exact sub_add_cancel _ _

def foldContraction_actual31 (ha : DiagonalEnriched.Acyclic A.cochain)
    (hA : ∀ i, Module.Projective R (A.cochain.X i)) : FoldIndexContraction31 A :=
  foldContraction_of_splits31 A (foldCycleSplits_actual31 A ha hA)

#print axioms foldCycleSplits_actual31
#print axioms foldContraction_of_splits31
#print axioms foldContraction_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
