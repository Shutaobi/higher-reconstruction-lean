import HigherReconstruction.HHBarKoszulPoint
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Bilinear extension on the *whole* homogeneous components,
including infinite-dimensional Koszul terms. -/

open BarTriangular (letter_single word_append)
open BarVariation (taylor taylor_word)

theorem by_fiber {A : Type*} {h : A → ℤ} (x : Letters k A)
    (hx : x ∈ Fiber k h n) (P : Letters k A → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ r : k, ∀ x, P x → P (r • x))
    (one : ∀ a, h a = n → P (Finsupp.single a 1)) : P x := by
  let S : Submodule k (Letters k A) := {
    carrier := {u | P u}
    zero_mem' := zero
    add_mem' := fun {u v} hu hv => add u v hu hv
    smul_mem' := fun r u hu => scale r u hu }
  change x ∈ S
  rw [← Finsupp.sum_single x]
  apply S.sum_mem
  intro a ha
  have hm : Finsupp.single a 1 ∈ S := one a (Unfold.fiber_iff.mp hx a ha)
  simpa using S.smul_mem (x a) hm

theorem taylor_two {A : Type*} (m : List A → Letters k A) (a c : A) :
    taylor m (BarTriangular.letter (Finsupp.single a 1) * BarTriangular.letter (Finsupp.single c 1)) = m [a,c] := by
  rw [letter_single,letter_single,one_smul,one_smul,← BarTriangular.word_append,taylor_word]
  rfl

theorem two_mem (b : I → P k I) (d : Bool) (e : p+q=n)
    (x : target k I d p) (y : target k I d q) :
    taylor (operations b d) (BarTriangular.letter x.val * BarTriangular.letter y.val) ∈ target k I d n := by
  refine by_fiber x.val x.property
    (fun u => taylor (operations b d) (BarTriangular.letter u * BarTriangular.letter y.val) ∈ target k I d n)
    (by dsimp only; rw [map_zero,zero_mul,map_zero];exact Submodule.zero_mem _)
    (fun u v hu hv => by dsimp only; rw [map_add,add_mul,map_add]; exact Submodule.add_mem _ hu hv)
    (fun r u hu => by dsimp only; rw [map_smul,smul_mul_assoc,map_smul];exact Submodule.smul_mem _ _ hu)
    ?_
  intro a ha
  refine by_fiber y.val y.property
    (fun v => taylor (operations b d) (BarTriangular.letter (Finsupp.single a 1) * BarTriangular.letter v) ∈ target k I d n)
    (by dsimp only; rw [map_zero,mul_zero,map_zero];exact Submodule.zero_mem _)
    (fun u v hu hv => by dsimp only; rw [map_add,mul_add,map_add]; exact Submodule.add_mem _ hu hv)
    (fun r u hu => by dsimp only; rw [map_smul,mul_smul_comm,map_smul];exact Submodule.smul_mem _ _ hu)
    ?_
  intro c hc
  rw [taylor_two]
  apply Unfold.fiber_iff.mpr
  intro s hs
  have hm := ((raw_grade b).support d [a,c] s hs).1
  simp only [BarTriangular.degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,ha,hc] at hm
  omega

#print axioms by_fiber
#print axioms two_mem
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
