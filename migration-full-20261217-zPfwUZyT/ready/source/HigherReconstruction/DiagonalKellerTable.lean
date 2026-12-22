import HigherReconstruction.DiagonalKellerPull

/-!
# Original (not normalized) coordinates, velocities and their point values
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ} (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open GeneratorAction
universe c d a
namespace Keller
variable {C : Type c} [CategoryTheory.Category.{d} C] [CategoryTheory.Preadditive C]
    {D : Triangles C} {X Y : C}
variable {A : Ambient k D} (M : Restriction A b X) (hM : Keller46 M)
  {J : Type v} [Fintype J] [DecidableEq J] {f : J → P k J} (N : Restriction A f Y)
  (hN : Keller46 N) (hc : Clean T b)
namespace Restriction

variable {G : P k J} {U : Finset J}

def coords (hM : Keller46 M) (hN : Keller46 N) (i : J) :=
  pull ad M N hM hN (-1) (Vector.z f i)

def speeds (hM : Keller46 M) (hN : Keller46 N)
    (hf : Splits G f) (hm : Flow.Maximal U G) (j : U) :=
  pull ad M N hM hN 0 (Vector.v j.val hf (free_derivative hm.1 j.property))

theorem commute (i j : J) :
    (source ad).bar.bracket (-1) (-1) (coords ad M N hM hN i) (coords ad M N hM hN j) = 0 := by
  rw [coords,coords,← pull_bracket,Vector.zz,map_zero]

theorem dual (hf : Splits G f) (hm : Flow.Maximal U G) (j : U) (i : J) :
    (source ad).bar.bracket 0 (-1) (speeds ad M N hM hN hf hm j) (coords ad M N hM hN i) =
      if j.val=i then strictOne ad else 0 := by
  rw [coords,speeds,← pull_bracket,Vector.vz]
  split
  · exact pull_one ad M hM N hN
  · exact map_zero _

theorem table (hf : Splits G f) (hm : Flow.Maximal U G) :
    (∀ i j, (source ad).bar.bracket (-1) (-1) (coords ad M N hM hN i)
      (coords ad M N hM hN j) = 0) ∧
    (∀ (j : U) (i : J), (source ad).bar.bracket 0 (-1) (speeds ad M N hM hN hf hm j)
      (coords ad M N hM hN i) = if j.val=i then strictOne ad else 0) ∧
    (∀ i, IsNilpotent (atOrigin ad hc (-1) ((source ad).bar.chi (-1) (coords ad M N hM hN i)))) :=
  ⟨commute ad M hM N hN, dual ad M hM N hN hf hm,origin_nil ad M hM N hN hc⟩

#print axioms commute
#print axioms dual
#print axioms table
end Restriction
end Keller
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
