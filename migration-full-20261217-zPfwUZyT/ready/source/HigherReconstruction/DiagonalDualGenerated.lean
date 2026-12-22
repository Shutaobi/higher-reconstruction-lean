import HigherReconstruction.DiagonalDualIterated
import HigherReconstruction.DiagonalPointGenerated
import HigherReconstruction.DiagonalHomLimit

/-!
# Actual Δ⊗Tᵣ* is generated from the real point Y

With zero-based indices the exponent here is r+1. The object lives on
the same S-module and has exactly the same D as the column tower.
No generic thick-membership hypothesis is used.
-/

namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalEnd DiagonalPoint DiagonalCurved DiagonalRight DiagonalResidue
open DiagonalRect DiagonalHom DiagonalPhi DiagonalMixed DiagonalWeights DiagonalDual DiagonalTower
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
   (F : MvPowerSeries I (Periodic k))

def deltaProbe : Probe (Coeff k I) (curvature F) where
  space := Base k I
  obj := diagonal F
  frame := diagonalFrame F

abbrev deltaStage (r : ℕ) := stage (deltaProbe F)
  (fun i : I ⊕ I => (X i : Coeff k I)^(r+1)) (axes I)
abbrev deltaRProbe (r : ℕ) := (deltaStage F r).bundle

theorem deltaStage_D (r : ℕ) : (deltaStage F r).d = approxD F r :=
  stage_D _ _ _

omit [CharZero k] in
theorem count_axes : (axes I).length = 2 * Fintype.card I := by
  simp [axes,Fintype.card_sum,two_mul]

def deltaTranslate (r : ℕ) :
    Natural (suspensions (2 * Fintype.card I) (rep (deltaRProbe F r).obj)) (layer F r) :=
  (count_axes (I := I)) ▸ translate (deltaProbe F)
    (fun i : I ⊕ I => (X i : Coeff k I)^(r+1)) (axes I)

theorem deltaTranslate_iso (r : ℕ) : (deltaTranslate F r).Iso := by
  have move (m : ℕ) (e : (axes I).length = m) :
      (e ▸ translate (deltaProbe F) (fun i : I ⊕ I => (X i : Coeff k I)^(r+1)) (axes I) :
        Natural (suspensions m (rep (deltaRProbe F r).obj)) (layer F r)).Iso := by
    subst m
    exact translate_iso _ _ _
  exact move _ count_axes

variable {F} {b : I → MvPowerSeries I (Periodic k)} (hb : Splits F b)

theorem dual_layers [DecidableEq I] (h : Nonlinear F) (r : ℕ) :
    Generated (rep (pair hb)) (rep (deltaRProbe F r).obj) :=
  from_ordinary (deltaProbe F) (fun i : I ⊕ I => (X i : Coeff k I)^(r+1))
    _ (axes I) (ordinary_layers hb h r)

#print axioms deltaStage_D
#print axioms count_axes
#print axioms deltaTranslate_iso
#print axioms dual_layers
end
end HigherReconstruction.DiagonalDualProbe
