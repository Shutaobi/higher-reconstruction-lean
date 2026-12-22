import D5ActualMeetFiniteStructureRetract

/-! Read one finite local structure retract as the native natural
frame on the same original window. Both squares are the genuine
restriction of the finitely many sheaf maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {W : X.Opens} {I : Type v} [Fintype I]

def NativeActualMeetFiniteStructureRetract.toChartRetract
    (F : NativeActualMeetFiniteStructureRetract T W I) :
    NativeActualChartFreeRetract T W I where
  inclusion V h := LinearMap.pi fun j =>
    (show chartSections V T →ₗ[chartRing V] chartRing V from
      nativeActualMeetMorphismInside (F.inclusion j) h)
  projection V h := ∑ j,
    (show chartRing V →ₗ[chartRing V] chartSections V T from
      nativeActualMeetMorphismInside (F.projection j) h).comp
        (LinearMap.proj j : (I → chartRing V) →ₗ[chartRing V] chartRing V)
  split V h x := by
    rw [LinearMap.sum_apply]
    exact F.sections_split h x
  readInclusion hVU hWV x j :=
    (nativeActualMeetMorphismInside_restrict (F.inclusion j) hVU hWV x).symm
  readProjection hVU hWV x := by
    simp only [LinearMap.sum_apply]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact nativeActualMeetMorphismInside_restrict (F.projection j) hVU hWV (x j)

theorem nativeActualPointwiseSplit_of_meetRetracts
    (walls : ∀ x : X, x ∈ W →
      ∃ (V : X.Opens) (_ : V ≤ W) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract T V (Fin n))) :
    NativeActualTPointwiseSplit T W := by
  intro x hx
  obtain ⟨V,hV,hxV,n,⟨P⟩⟩ := walls x hx
  exact ⟨V,hV,hxV,n,⟨P.toChartRetract⟩⟩

#print axioms NativeActualMeetFiniteStructureRetract.toChartRetract
#print axioms nativeActualPointwiseSplit_of_meetRetracts
end HigherReconstruction.D5ActualAffine
end
