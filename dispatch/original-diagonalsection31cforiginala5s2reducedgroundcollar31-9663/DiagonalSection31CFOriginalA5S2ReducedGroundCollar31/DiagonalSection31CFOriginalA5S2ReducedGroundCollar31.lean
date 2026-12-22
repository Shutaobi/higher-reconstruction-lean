import HigherReconstruction.DiagonalSection31CFOriginalA5RealTwoGroundWithoutClean31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoidSmooth31
import Mathlib.Tactic.NormNum

/-! Actual C̄₁,₁ face of the forgotten pair: the single aerial
collapses and the retained real point stays outside. The empty
codimension-one graph is forced by the genuine dimension 1.
The two choices of before retain the two distinct endpoints.
No choice of compactification or smooth topology is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

def cf31A5ReducedGroundCodim31 : Codim 0 1 where
  arcs := ∅
  dimension_pos := by
    rw [HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.dimension]
    decide
  card := by
    rw [HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.dimension]
    rfl
  proper := by
    intro a h
    exact (Finset.notMem_empty a h).elim

def cf31A5ReducedGroundFace31 (l : Fin 2) : RealFace cf31A5ReducedGroundCodim31 where
  aerials := Finset.univ
  grounds := ∅
  before := l.val
  interval := by
    intro i
    rw [Finset.card_empty,add_zero]
    constructor
    · intro h
      exact (Finset.notMem_empty i h).elim
    · intro h
      exact (not_lt_of_ge h.1 h.2).elim
  prefix_bound := by
    rw [Finset.card_empty,add_zero]
    exact Nat.le_of_lt_succ l.isLt
  nontrivial := by simp
  quotient_nontrivial := by simp

theorem cf31A5ReducedGroundFace_positive31 (l : Fin 2) :
    0 < (cf31A5ReducedGroundFace31 l).aerials.card := by
  change 0 < (Finset.univ : Finset (Fin 1)).card
  rw [Finset.card_univ,Fintype.card_fin]
  decide

theorem cf31A5ReducedGroundFace_two31 (l : Fin 2) :
    1-(cf31A5ReducedGroundFace31 l).grounds.card+1 = 2 := by
  change 1-(∅ : Finset (Fin 1)).card+1 = 2
  rw [Finset.card_empty]

def cf31A5ReducedGroundOutside31 (l : Fin 2) :
    {j : Fin 1 // j ∉ (cf31A5ReducedGroundFace31 l).grounds} :=
  ⟨0,Finset.notMem_empty _⟩

def cf31A5ReducedGroundInnerChart31 (l : Fin 2) :
    OpenChart ℝ ((cf31A5ReducedGroundFace31 l).aerials.card-1) (cf31A5ReducedGroundFace31 l).grounds.card := by
  change OpenChart ℝ ((Finset.univ : Finset (Fin 1)).card-1) (∅ : Finset (Fin 1)).card
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_empty]
  change OpenChart ℝ 0 0
  refine ⟨0,?_,?_,?_⟩
  · intro i
    have hi := i.isLt
    have he : i = 0 := Fin.ext (by omega)
    subst i
    change (0:ℝ) < 1
    exact zero_lt_one
  · intro i j _
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (by omega)
  · intro i
    exact Fin.elim0 i

theorem cf31A5ReducedGround_mergedRank31 (l : Fin 2) :
    (cfRealExactGroundMark31 (cf31A5ReducedGroundFace31 l)).val = l.val :=
  cfRealExactGroundMark_rank31 (cf31A5ReducedGroundFace31 l)

#print axioms cf31A5ReducedGroundCodim31
#print axioms cf31A5ReducedGroundFace31
#print axioms cf31A5ReducedGroundInnerChart31
#print axioms cf31A5ReducedGround_mergedRank31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
