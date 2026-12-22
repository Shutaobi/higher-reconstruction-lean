import HigherReconstruction.D5GeoCompletedChartRank

/-! The McKay-frame test from the finite projective columns; the
singleton is only a parameter space for closed-fibre dimension. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
universe u
variable {R A D : Type u} {ι : Type*} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] [Ring D]
set_option maxHeartbeats 1000000

theorem finite_frame {t : R} (ht : t ∈ IsLocalRing.maximalIdeal R)
    (r : A →+* D) (ker : ∀ x : A, r x = 0 ↔ ∃ y, t • y = x)
    (e : ι → A) (f : ι → D) (basic : Summands.Basic f) (read : r ∘ e = f) :
    ∃ (B : Type u) (_ : Ring B) (X : Type u) (_ : TopologicalSpace X)
      (_ : PreconnectedSpace X) (φ : A →+* B) (x : X),
      Nonempty (Summands.FiberRank φ x) ∧ Summands.Basic (φ ∘ e) := by
  have hu : (Set.univ : Set PUnit.{u+1}).Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
  letI : PreconnectedSpace PUnit.{u+1} := ⟨hu.isPreconnected⟩
  refine ⟨D,inferInstance,PUnit.{u+1},inferInstance,inferInstance,r,PUnit.unit,?_,?_⟩
  · exact ⟨closedFiberRank (R:=R) (A:=A) (T:=D) ht r ker⟩
  · rw [read]
    exact basic

#print axioms finite_frame
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
