import HigherReconstruction.HHBarCharHExtUnaryDecode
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
namespace Taylor
variable {A B C : Type*} {g : A → ℤ} {h : B → ℤ} {m : List A → Letters k A}
    {r : List B → Letters k B} {f : List A → Letters k B}
theorem post (u : Letters k B →ₗ[k] Letters k C) (f : List A → Letters k B) :
    expand (fun w => u (f w)) = (diagonal u).toLinearMap.comp (expand f) := by
  symm
  apply HHBarMap.ext_word
  intro w
  simp only [LinearMap.comp_apply,expand_word,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  change diagonal u ((p.map (BarTriangular.letter ∘ f)).prod) =
    (p.map (BarTriangular.letter ∘ (fun w => u (f w)))).prod
  rw [map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro w _
  exact diagonal_letter _ _

def conjugate (u : Letters k A ≃ₗ[k] Letters k B) (d : Module.End k (Words k B)) :
    Module.End k (Words k A) :=
  (diagonalIso u).symm.toLinearMap.comp (d.comp (diagonalIso u).toLinearMap)

theorem commutes (u : Letters k A ≃ₗ[k] Letters k B) {d : Module.End k (Words k A)}
    {d' : Module.End k (Words k B)} (chain : (expand f).comp d = d'.comp (expand f)) :
    (expand (fun w => u.symm (f w))).comp d =
      (conjugate u d').comp (expand (fun w => u.symm (f w))) := by
  have e : expand (fun w => u.symm (f w)) =
      (diagonalIso u).symm.toLinearMap.comp (expand f) := post u.symm.toLinearMap f
  rw [e,LinearMap.comp_assoc,chain]
  apply LinearMap.ext
  intro z
  simp [conjugate]

#print axioms post
#print axioms commutes
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
