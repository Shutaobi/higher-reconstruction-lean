import HigherReconstruction.HHBarCharHExtPolarContact
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Axis.Residual Axis.Residual.Small PointRecovery.Corner PointRecovery.Morita
open FormalShiftDerivatives Axis.MatrixBar.FirstJet

namespace Polar
variable [Fintype J] {y w : J → I} {o : Option I} {T : Finset I} {i : I}

variable {r : Rest (axes y w o) → P k (Rest (axes y w o))}
    {h : P k (Rest (axes y w o))}

namespace Coordinates
variable [CharZero k] (P0 : Coordinates y w o)
include P0

/-- A single straightening step. The full and residual equations are
contact-equivalent to their respective new equations, not merely identified
up to a non-explicit coordinate choice. -/
theorem raise
    (d : h ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3)
    (e : FormalCoordinateErasure.erase T (splitF y w o h) = splitF y w o h)
    (s : ¬Flow.Maximal T (splitF y w o h)) :
    ∃ (j : Rest (axes y w o)), j.val ∉ T ∧
      ∃ g : P k (Rest (axes y w o)),
        g ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3 ∧
        Contact h g ∧ Contact (splitF y w o h) (splitF y w o g) ∧
        FormalCoordinateErasure.erase (insert j.val T) (splitF y w o g) = splitF y w o g := by
  obtain ⟨i,hi,D,v,a,logF⟩ := gain e s
  let j : Rest (axes y w o) := ⟨i,P0.residual_axis d v logF⟩
  let g : P k (Rest (axes y w o)) := FormalCoordinateErasure.erase {j} h
  have r : FormalCoordinateErasure.erase {i} (splitF y w o h) = splitF y w o g :=
    erase_splitF j h
  have u : restrictD (axes y w o) D (X j) = 1 := by
    rw [restrictD_X,show D (X j.val) = 1 from v,map_one]
  refine ⟨j,hi,g,erase_order _ d,Flow.straighten j _ u _ _ (restrictD_log D logF),?_,?_⟩
  · rw [← r]
    exact Flow.straighten i D v _ _ logF
  · rw [← r]
    exact Flow.erase_further i e

/-- Finite induction retaining both contact equations at every stage.
No compactness or closed-image hypothesis appears. -/
theorem maximize
    (d : h ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3)
    (e : FormalCoordinateErasure.erase T (splitF y w o h) = splitF y w o h) :
    ∃ (g : P k (Rest (axes y w o))) (U : Finset I),
      T ⊆ U ∧ g ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3 ∧
      Contact h g ∧ Contact (splitF y w o h) (splitF y w o g) ∧
      Flow.Maximal U (splitF y w o g) := by
  suffices ∀ (n : ℕ) (x : P k (Rest (axes y w o))) (V : Finset I),
      Fintype.card I ≤ V.card+n →
      x ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3 →
      FormalCoordinateErasure.erase V (splitF y w o x) = splitF y w o x →
      ∃ (g : P k (Rest (axes y w o))) (U : Finset I),
        V ⊆ U ∧ g ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3 ∧
        Contact x g ∧ Contact (splitF y w o x) (splitF y w o g) ∧
        Flow.Maximal U (splitF y w o g) from
    this (Fintype.card I) h T (by omega) d e
  intro n
  induction n with
  | zero =>
    intro x V hn dx ex
    refine ⟨x,V,Finset.Subset.refl _,dx,Contact.refl _,Contact.refl _,ex,?_⟩
    intro _ _ _ U _ _ _
    exact U.card_le_univ.trans (by simpa using hn)
  | succ n ih =>
    intro x V hn dx ex
    by_cases m : Flow.Maximal V (splitF y w o x)
    · exact ⟨x,V,Finset.Subset.refl _,dx,Contact.refl _,Contact.refl _,m⟩
    obtain ⟨j,hj,l,dl,cl,fl,el⟩ := P0.raise dx ex m
    obtain ⟨g,U,eU,gd,cg,fg,mg⟩ := ih l (insert j.val V)
      (by rw [Finset.card_insert_of_notMem hj];omega) dl el
    exact ⟨g,U,Finset.Subset.trans (Finset.subset_insert _ _) eU,gd,cl.trans cg,fl.trans fg,mg⟩

#print axioms raise
#print axioms maximize
end Coordinates
end Polar
end HExt
end HigherReconstruction.Characteristic.K
