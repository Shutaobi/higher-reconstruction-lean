import HigherReconstruction.D5GeoCompletedChartEndomorphism

/-! The checked original projective End comparison carries the marked free
split, including its literal tensor unit. No new frame is chosen after any
of the two scalar changes. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u
variable (A S V : Type u) [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup V] [Module A V] [Module.Finite A V] [Module.Projective A V]

theorem projectiveEnd_reads_originalFreeSplit
    (j : A →ₗ[A] V) (p : V →ₗ[A] A) (e₀ : Module.End A V)
    (split : p.comp j = LinearMap.id) (mark : j.comp p = e₀) :
    (p.baseChange S).comp (j.baseChange S) = LinearMap.id ∧
      projectiveEnd A S V ((1 : S) ⊗ₜ[A] e₀) = (j.baseChange S).comp (p.baseChange S) := by
  constructor
  · have h := congrArg (fun f : Module.End A A => f.baseChange S) split
    simpa only [LinearMap.baseChange_comp, LinearMap.baseChange_id] using h
  · calc
      _ = e₀.baseChange S := projectiveEnd_original A S V e₀
      _ = (j.comp p).baseChange S := congrArg (fun f : Module.End A V => f.baseChange S) mark.symm
      _ = _ := LinearMap.baseChange_comp p j

theorem projectiveEnd_reads_originalFreeUnit
    (j : A →ₗ[A] V) (p : V →ₗ[A] A) (e₀ : Module.End A V)
    (split : p.comp j = LinearMap.id) (mark : j.comp p = e₀) (a : S) :
    projectiveEnd A S V ((1 : S) ⊗ₜ[A] e₀) (a ⊗ₜ[A] j (1 : A)) =
      a ⊗ₜ[A] j (1 : A) := by
  rw [projectiveEnd_original, ← mark, LinearMap.baseChange_tmul]
  have h : p (j (1 : A)) = 1 := LinearMap.congr_fun split 1
  change a ⊗ₜ[A] j (p (j (1 : A))) = _
  rw [h]

#print axioms projectiveEnd_reads_originalFreeSplit
#print axioms projectiveEnd_reads_originalFreeUnit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
