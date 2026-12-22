import HigherReconstruction.DiagonalBRTVSYStalkStalkBoundedCycles
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedQInput
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open StalkBounded (object ordinaryCycles)
open BoundedQuotient (Word zeroWord wordD31 wordIn wordD31_wordIn_zero)
universe u
variable {k R I : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R
def selectedCycle :=
  ordinaryCycles (M:=C₀) (N:=K₀) (s.comparison h hb)
def selectedWord (K : BoundedCoh R → Prop) :
    Word k K (object C₀) (object K₀) 0 :=
  zeroWord k K (selectedCycle s h hb).val
theorem selected_read_same :
    (selectedCycle s h hb).val 0 = (StalkComplex.selectedChain k s h hb).app 0 := rfl
theorem selectedWord_cycle (K : BoundedCoh R → Prop) :
    wordD31 k K 0 (selectedWord s h hb K) = 0 := by
  change wordD31 k K 0 (wordIn k K (A:=object C₀) (B:=object K₀) 0 0
    (ULift.up (selectedCycle s h hb).val)) = 0
  rw [wordD31_wordIn_zero]
  change wordIn k K (A:=object C₀) (B:=object K₀) 0 (0+1)
    (ULift.up (BoundedCoh.delta 0 (selectedCycle s h hb).val)) = 0
  rw [(selectedCycle s h hb).property]
  change wordIn k K (A:=object C₀) (B:=object K₀) 0 (0+1) 0 = 0
  exact map_zero _
#print axioms selected_read_same
#print axioms selectedWord_cycle
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedQInput
end
