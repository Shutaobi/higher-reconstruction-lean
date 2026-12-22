import HigherReconstruction.HR67GZOriginalJunctionOuter

/-! The zero tensor power is the actual vertex algebra. Its coordinates
are exactly the empty native paths, whose two labels coincide. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def vdBOriginalLengthZeroPath (i : I) : OriginalLengthWord q 0 :=
  ⟨(endpointEmptyWord q i).val, rfl⟩

theorem vdBOriginalLengthZeroPath_all (p : OriginalLengthWord q 0) :
    vdBOriginalLengthZeroPath q (originalWordStart q 0 p) = p := by
  rcases p with ⟨⟨i, w, hv⟩, hw⟩
  change w.length = 0 at hw
  have he : w = [] := List.length_eq_zero_iff.mp hw
  subst w
  rfl

theorem vdBOriginalLengthZero_finishes (p : OriginalLengthWord q 0) :
    originalWordFinish q 0 p = originalWordStart q 0 p := by
  exact (congrArg (originalWordFinish q 0) (vdBOriginalLengthZeroPath_all q p)).symm

def vdBOriginalLengthZeroEquiv :
    letI := endpointModule (k:=k) (originalWordStart q 0)
    (I → k) ≃ₗ[I → k] (OriginalLengthWord q 0 → k) := by
  letI : Module (I → k) (OriginalLengthWord q 0 → k) :=
    endpointModule (k:=k) (originalWordStart q 0)
  exact
    { toFun := fun s p => s (originalWordStart q 0 p)
      invFun := fun x i => x (vdBOriginalLengthZeroPath q i)
      left_inv := fun _ => rfl
      right_inv := fun x => funext fun p => congrArg x (vdBOriginalLengthZeroPath_all q p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem vdBOriginalLengthZeroEquiv_read (s : I → k) (p : OriginalLengthWord q 0) :
    letI := endpointModule (k:=k) (originalWordStart q 0)
    vdBOriginalLengthZeroEquiv (k:=k) q s p = s (originalWordStart q 0 p) := rfl

theorem vdBOriginalLengthZeroEquiv_both (s t x : I → k) (p : OriginalLengthWord q 0) :
    letI := endpointModule (k:=k) (originalWordStart q 0)
    vdBOriginalLengthZeroEquiv (k:=k) q (s * t * x) p =
      (s (originalWordStart q 0 p) * t (originalWordFinish q 0 p)) *
        vdBOriginalLengthZeroEquiv (k:=k) q x p := by
  letI : Module (I → k) (OriginalLengthWord q 0 → k) :=
    endpointModule (k:=k) (originalWordStart q 0)
  change (s (originalWordStart q 0 p) * t (originalWordStart q 0 p)) * x (originalWordStart q 0 p) =
    (s (originalWordStart q 0 p) * t (originalWordFinish q 0 p)) * x (originalWordStart q 0 p)
  rw [vdBOriginalLengthZero_finishes q p]

#print axioms vdBOriginalLengthZeroPath_all
#print axioms vdBOriginalLengthZeroEquiv
#print axioms vdBOriginalLengthZeroEquiv_both
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
