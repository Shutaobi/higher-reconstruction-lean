import HigherReconstruction.PaperJoins.Sec033ActualDegreeTwoPeriodFoldQuasiComplex

/-! The actual native H0 and H1 are the cohomologies of the literal
parity fold, not merely isomorphic to some chosen spaces. Identify
the two cycle and boundary predicates; hence their quotient
presentations coincide. Used to apply ordinary field-minimal-model
existence to the actual native fold. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v
variable {k : Type u} [Field k] {D : Cochain.{u,v} k}
variable (P : ActualDegreeTwoPeriod33 D)

theorem actualFoldEvenCycleIff33 (x : D.X 0) : P.evenDiff x=0 ↔ D.d 0 x=0 := Iff.rfl

theorem actualFoldOddCycleIff33 (x : D.X 1) : P.oddDiff x=0 ↔ D.d 1 x=0 := by
  change (P.up 0).symm (D.d 1 x)=0 ↔ D.d 1 x=0
  constructor
  · intro h
    apply (P.up 0).symm.injective
    rw [map_zero]
    exact h
  · intro h
    rw [h,map_zero]

theorem actualFoldEvenBoundaryIff33 (x : D.X 0) :
    (∃ w : D.X 1,P.oddDiff w=x) ↔ ∃ w : D.X (-1),D.d (-1) w=x := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨(P.up (-1)).symm w,?_⟩
    rw [←P.oddDiff_previous33,LinearEquiv.apply_symm_apply]
    exact hw
  · rintro ⟨w,hw⟩
    exact ⟨P.up (-1) w,(P.oddDiff_previous33 w).trans hw⟩

theorem actualFoldOddBoundaryIff33 (x : D.X 1) :
    (∃ w : D.X 0,P.evenDiff w=x) ↔ ∃ w : D.X 0,D.d 0 w=x := Iff.rfl

#print axioms actualFoldEvenCycleIff33
#print axioms actualFoldOddCycleIff33
#print axioms actualFoldEvenBoundaryIff33
#print axioms actualFoldOddBoundaryIff33
end HigherReconstruction.DiagonalTower
