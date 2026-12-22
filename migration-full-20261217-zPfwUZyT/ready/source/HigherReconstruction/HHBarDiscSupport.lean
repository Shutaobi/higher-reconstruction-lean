import HigherReconstruction.HHBarDiscProd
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
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! Reading the output at u=1, exterior length controls every coefficient
in the palette. Here the signs and scalar configuration weights are arbitrary:
only edge incidence and the actual angular-weight vanishing on a missed
external vertex enter. -/

namespace Graph
variable (T : Palette k I)

def encode : Exterior k I →ₗ[k] Letters k T.S := Unfold.forget.comp T.basic.repr.toLinearMap

theorem encode_one : encode T 1 = Finsupp.single T.u 1 := by
  change Unfold.forget (T.basic.repr T.u.val) = _
  rw [← T.basic_axis,T.basic.repr_self,Unfold.forget_single]

theorem encode_size {x : Exterior k I} (hx : x ∈ layer k I p) (a : T.S)
    (ha : a ∈ (encode T x).support) : T.g a = p-1 := by
  classical
  have hp : 0 ≤ p := by
    by_contra! e
    rw [negative hx e,map_zero] at ha
    simp at ha
  let S := T.evenFrame
  have h : x ∈ (evenLayers k I).slice p.toNat := layer_exact hx
  change a ∈ (Unfold.forget (T.basic.repr x)).support at ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  have t : T.size z.1 = p.toNat := by
    by_contra ne
    apply Finsupp.mem_support_iff.mp hz
    change S.e z ≠ p.toNat at ne
    change S.basis.coord z x = 0
    rw [← S.coord z,LinearMap.comp_apply,Layers.project_slice _ _ h,
      if_neg (Ne.symm ne),map_zero]
  rw [Palette.g,t,Int.toNat_of_nonneg hp]

structure Summand where
  shape : Smith.Profile I
  weight : List T.S → k
  missed : ∀ s ∈ shape.external, s = [] → ∀ w, weight w = 0

namespace Summand
variable {T} (G : Summand T)

/-- The angular coefficient includes the graph orientation and all Koszul
signs. Internal incoming flags act on scalar vertices after the scalar is
pulled outside. No nonvanishing of the angular coefficient is assumed. -/
def eval (w : List T.S) : Letters k T.S :=
  G.weight w • encode T (inside G.shape.internal * run T G.shape.external w)

theorem unit {w : List T.S} (h : T.u ∈ w) : G.eval w = 0 := by
  by_cases e : ∃ v ∈ G.shape.external, v = []
  · obtain ⟨v,hv,rfl⟩ := e
    rw [eval,G.missed [] hv rfl w,zero_smul]
  have t : ∀ v ∈ G.shape.external, v ≠ [] := fun v hv h => e ⟨v,hv,h⟩
  rw [eval,run_unit T t h,mul_zero,map_zero,smul_zero]

theorem support {w : List T.S} {a : T.S} (ha : a ∈ (G.eval w).support) :
    G.shape.valence.length + 2 ≤ w.length ∧ T.g a =
      degree T.g w + 1 - 2*(G.shape.valence.length:ℤ) := by
  have e := Finsupp.mem_support_iff.mp ha
  have hi : inside (k:=k) G.shape.internal ≠ 0 := by
    intro t
    exact e (by rw [eval,t,zero_mul,map_zero,smul_zero,Finsupp.zero_apply])
  have hv : run T G.shape.external w ≠ 0 := by
    intro t
    exact e (by rw [eval,t,mul_zero,map_zero,smul_zero,Finsupp.zero_apply])
  have l := match_len T hv
  have b := inside_bad hi
  have d := G.shape.drop b
  rw [eval,inside_ok _ b,one_mul] at ha
  have u := encode_size T (run_degree T G.shape.external w) a (Finsupp.support_smul ha)
  exact ⟨G.shape.arity.trans_eq l.symm,by omega⟩

end Summand
end Graph
#print axioms Graph.encode_size
#print axioms Graph.Summand.unit
#print axioms Graph.Summand.support
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
