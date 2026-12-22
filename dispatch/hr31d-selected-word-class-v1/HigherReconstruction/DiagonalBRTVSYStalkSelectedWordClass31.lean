import HigherReconstruction.DiagonalBRTVSYStalkSelectedQInput
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordCochain31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedWordClass31
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open StalkBounded (object ordinaryCycles)
open BoundedQuotient (wordCochain31 wordZeroCycle31 wordZeroCycle31_same wordZeroClass31 wordZeroClass31_is_literal)
open DiagonalClasses (H cycles cls)
universe u
variable {k R I : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R

def selectedWordCycle31 (K : BoundedCoh R → Prop) :
    cycles (wordCochain31 k K (object C₀) (object K₀)) 0 :=
  ⟨SelectedQInput.selectedWord s h hb K, SelectedQInput.selectedWord_cycle s h hb K⟩

def selectedWordClass31 (K : BoundedCoh R → Prop) :
    H (wordCochain31 k K (object C₀) (object K₀)) 0 :=
  cls (wordCochain31 k K (object C₀) (object K₀)) 0 (selectedWordCycle31 s h hb K)

theorem selectedWordClass31_actual (K : BoundedCoh R → Prop) :
    selectedWordClass31 s h hb K = wordZeroClass31 k K 0
      (ordinaryCycles (M:=C₀) (N:=K₀) (s.comparison h hb)).val
      (ordinaryCycles (M:=C₀) (N:=K₀) (s.comparison h hb)).property := by
  rw [wordZeroClass31_is_literal]
  unfold selectedWordClass31
  apply congrArg (cls (wordCochain31 k K (object C₀) (object K₀)) 0)
  apply Subtype.ext
  exact (wordZeroCycle31_same k K 0 (SelectedQInput.selectedCycle s h hb).val
    (SelectedQInput.selectedCycle s h hb).property).symm

#print axioms selectedWordCycle31
#print axioms selectedWordClass31_actual
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedWordClass31
end
