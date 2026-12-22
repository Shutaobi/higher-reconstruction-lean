import HigherReconstruction.JQBoundary

/-!
# Marking forced by the specified unary coefficient
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect
  BarConcreteLifting HHBarMap HHArityCone
open HHPrimitive HHPrimitive.COS
universe u
variable {k R I : Type u} [Field k] [Ring R] [Algebra k R]
  {U : Model k I R}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 170000

namespace Bare
variable (s : Bare U)

def model : Model k s.J R where
  g := s.g
  u := s.unit
  m := s.m
  proj := s.projection
  nonpos := s.nonpos
  grade := s.grade
  unitGrade := s.unitGrade
  unitUnary := s.minimal _
  unitLeft := s.unitLeft
  unitRight := s.unitRight
  unitHigher := s.unitHigher
  projUnit := s.projUnit
  projGrade := s.projGrade
  projUnary a := by rw [s.minimal,map_zero]
  projPair a b ha _ := s.projPair a b ha
  square := s.square

def transition : Transition s.model U where
  f := s.f
  grade := s.weight
  strict := s.strict
  id0 a _ := (s.projected a).symm
  amap := s.commute

theorem unary_bijective :
    Function.Bijective (Unary.onH (s.model.d₁_unary U s.transition.amap)) :=
  (Unary.bijective_iff _).mpr s.qi

/-- An unmarked map may act nontrivially on cohomology. For this
fixed map there is exactly one possible projection respecting both
weights and its actual unary term, without modifying the target. -/
theorem determines (p : Letters k s.J →ₗ[k] R)
    (kill : ∀ a, s.g a ≠ -1 → p (Finsupp.single a 1) = 0)
    (read : ∀ a, s.g a = -1 → U.proj (s.f [a]) = p (Finsupp.single a 1)) :
    p = s.projection := by
  apply ext_letter
  intro a
  by_cases h : s.g a = -1
  · rw [s.projected,read _ h]
  · rw [kill _ h,s.projGrade _ h]

#print axioms model
#print axioms transition
#print axioms unary_bijective
#print axioms determines
end Bare
end HigherReconstruction.PeifferBar.NCCR
