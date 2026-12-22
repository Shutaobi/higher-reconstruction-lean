import HigherReconstruction.HHBarCharHyperProject
import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.DiagonalExteriorWord
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open DiagonalPowerBoxes PointRecovery ExteriorCoordinates

/-! Every basis slot is an eigenvector of each pure vacuum projector.
The corrected e₂₂ is not diagonal, and diagonalization of that
operator is not claimed. -/
section Words
variable (A : Type*) [CommRing A]

theorem basis_word (N : ℕ) (j : Idx N) :
    ∃ l : List (Fin N), DiagonalExterior.word A l = exteriorFinBasis A N j := by
  induction N with
  | zero => exact ⟨[],(expand_zero A j).symm⟩
  | succ n ih =>
    cases j with
    | inl j =>
      obtain ⟨l,e⟩ := ih j
      exact ⟨l.map Fin.succ,by rw [word_map _ (insertFin A n) (insert_single n),e,expand_old]⟩
    | inr j =>
      obtain ⟨l,e⟩ := ih j
      exact ⟨0::l.map Fin.succ,by
        rw [DiagonalExterior.word,word_map _ (insertFin A n) (insert_single n),e,expand_new,axis_single]⟩

theorem pi_word (j : Leg I) :
    ∃ l : List I, DiagonalExterior.word A l = exteriorPiBasis A I j := by
  let f := (Fintype.equivFin I).symm
  let L := (piCongr A f).toLinearMap
  have he (i : Fin (Fintype.card I)) : L (Pi.single i 1) = Pi.single (f i) 1 := by
    funext j
    change (Pi.single i 1 : Fin (Fintype.card I) → A) (f.symm j) = _
    simp only [Pi.single_apply,Equiv.symm_apply_eq]
  obtain ⟨l,e⟩ := basis_word A _ j
  refine ⟨l.map f,?_⟩
  rw [word_map _ L he,e,exteriorPiBasis,Module.Basis.map_apply]
  rfl
end Words

abbrev fuel (k : Type*) [Field k] (a : I) := c (P k I) a * rise k a

theorem fuel_fixes {z : Space k I} (h : c (P k I) a z=0) : fuel k a z = z := by
  have e := DFunLike.congr_fun (Axis.pair k a).law z
  rw [LinearMap.add_apply,Module.End.mul_apply (f:=rise k a), h,map_zero,add_zero] at e
  exact e

theorem fuel_word (k : Type*) [Field k] (a : I) (l : List I) :
    let z := DiagonalExterior.word (Target k I) l
    fuel k a z = z ∨ fuel k a z = 0 := by
  induction l with
  | nil => exact Or.inl (fuel_fixes (CliffordAlgebra.contractLeft_one 0 _))
  | cons i l ih =>
    let z := DiagonalExterior.word (Target k I) l
    change fuel k a (rise k i z) = rise k i z ∨ fuel k a (rise k i z) = 0
    by_cases h : a=i
    · subst i
      right
      change (c (P k I) a * rise k a * rise k a) z=0
      rw [mul_assoc,(Axis.pair k a).aa,mul_zero]
      rfl
    · have e : fuel k a * rise k i = rise k i * fuel k a :=
        (anti_cr (k:=k) h).product (anti_rr _ _ _)
      rw [← Module.End.mul_apply,e,Module.End.mul_apply]
      rcases ih with b|b
      · left; exact congrArg (rise k i) b
      · right; exact (congrArg (rise k i) b).trans (map_zero _)

abbrev basis (k I : Type*) [Field k] [Fintype I] := exteriorPiBasis (Target k I) I

theorem eigen (k : Type*) [Field k] (a : I) (i : Leg I) :
    fuel k a (basis k I i) = basis k I i ∨ fuel k a (basis k I i) = 0 := by
  obtain ⟨l,h⟩ := pi_word (Target k I) i
  rw [basis,← h]
  exact fuel_word k a l

#print axioms eigen


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
