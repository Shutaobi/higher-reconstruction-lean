import HigherReconstruction.HHBarCharResidualClean
import HigherReconstruction.HHBarCharHyperProject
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

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

variable {y w : J → I} {o : Option I}

/-- The variables removed by stabilization, including the optional
one-variable square but never variables omitted from the residual
series. -/
def axes (y w : J → I) (o : Option I) [Fintype J] : Finset I :=
  Finset.univ.filter fun i => (∃ j, i = y j) ∨ (∃ j, i = w j) ∨ some i = o

def dual (y w : J → I) (o : Option I) (i : I) : Option I := by
  classical
  exact if h : ∃ j, i = w j then some (y h.choose)
    else if some i = o then some i else none

/-- Only assertions on coefficients of the given Koszul splitting;
the separated polynomial and arbitrary formal residual do not need
to be assigned any derivative or cohomology classes. -/
structure Layout [Fintype J] (B : Blocks T b y w) (o : Option I) : Prop where
  square : ∀ i, some i = o → b i = X i
  residual : ∀ i ∈ axes y w o, ∀ j ∉ axes y w o, erase {i} (b j) = b j

theorem mem_axes [Fintype J] :
    i ∈ axes y w o ↔ (∃ j, i = y j) ∨ (∃ j, i = w j) ∨ some i = o := by
  simp only [axes,Finset.mem_filter,Finset.mem_univ,true_and]

variable [Fintype J] {B : Blocks T b y w}
namespace Layout
variable (L : Layout B o)
include L

theorem not_l (j : J) : some (y j) ≠ o := by
  intro h
  have e := (B.col j).symm.trans (L.square _ h)
  exact B.apart j j (MvPowerSeries.X_inj.mp e).symm

theorem not_r (j : J) : some (w j) ≠ o := by
  intro h
  have e := (L.square _ h).symm.trans (B.zero j)
  have a := congrArg (MvPowerSeries.coeff (Finsupp.single (w j) 1)) e
  rw [coeff_X,if_pos rfl,map_zero] at a
  exact one_ne_zero a

theorem first (j : J) : dual y w o (y j) = none := by
  rw [dual,dif_neg (fun h => B.apart j h.choose h.choose_spec),if_neg (L.not_l _)]

theorem second (j : J) : dual y w o (w j) = some (y j) := by
  have a : ∃ i, w j = w i := ⟨j,rfl⟩
  rw [dual,dif_pos a,← B.inj a.choose_spec]

theorem last (h : some i = o) : dual y w o i = some i := by
  have e : ¬∃ j, i=w j := by
    rintro ⟨j,rfl⟩;exact L.not_r j h
  rw [dual,dif_neg e,if_pos h]

theorem dual_left (i : I) (j : J) : dual y w o i = some (y j) ↔ i = w j := by
  constructor
  · intro h
    unfold dual at h
    split at h
    · rename_i e
      have a := Option.some.inj h
      rw [e.choose_spec]
      exact MvPowerSeries.X_inj.mp ((B.col _).symm.trans ((congrArg b a).trans (B.col _)))
    · split at h
      · rename_i e
        exact False.elim (L.not_l j ((congrArg some (Option.some.inj h).symm).trans e))
      · contradiction
  · rintro rfl;exact L.second _

theorem dual_right (i : I) (j : J) : dual y w o i ≠ some (w j) := by
  intro h
  unfold dual at h
  split at h
  · exact B.apart _ j (Option.some.inj h)
  · split at h
    · rename_i e; exact L.not_r j ((congrArg some (Option.some.inj h).symm).trans e)
    · contradiction

theorem dual_square (h : some i = o) (j : I) : dual y w o j = some i ↔ j=i := by
  constructor
  · intro a
    unfold dual at a
    split at a
    · exact False.elim (L.not_l _ ((congrArg some (Option.some.inj a)).trans h))
    · split at a
      · exact Option.some.inj a
      · contradiction
  · rintro rfl;exact L.last h

theorem polarized : Polarized (dual y w o) (axes y w o) b := by
  intro i hi j
  by_cases hj : j ∈ axes y w o
  · rcases mem_axes.mp hj with ⟨l,rfl⟩ | ⟨l,rfl⟩ | e
    · rw [B.col,erase_X]
      by_cases h : i=w l
      · rw [if_pos ((L.dual_left i l).mpr h),h,sub_self,if_pos (Finset.mem_singleton_self _)]
      · rw [if_neg (mt (L.dual_left _ _).mp h),sub_zero,if_neg (mt Finset.mem_singleton.mp (Ne.symm h))]
    · rw [B.zero,map_zero,if_neg (L.dual_right _ _),sub_zero]
    · rw [L.square j e,erase_X]
      by_cases h : i=j
      · rw [if_pos ((L.dual_square e i).mpr h),h,sub_self,if_pos (Finset.mem_singleton_self _)]
      · rw [if_neg (mt (L.dual_square e i).mp h),sub_zero,if_neg (mt Finset.mem_singleton.mp (Ne.symm h))]
  · have e : dual y w o i ≠ some j := by
      intro h
      apply hj
      rw [mem_axes]
      unfold dual at h
      split at h
      · exact Or.inl ⟨_,(Option.some.inj h).symm⟩
      · split at h
        · rename_i a;exact Or.inr (Or.inr (h.symm.trans a))
        · contradiction
    rw [if_neg e,sub_zero,L.residual i hi j hj]

#print axioms dual_left
#print axioms polarized
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
