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
/-! On the underlying complexes, the lifted arrow induces an actual
k-linear equivalence to ker(d)/im(d) of the integer Koszul model. -/

namespace Arrow
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A} (u : Arrow b d h m)
abbrev source (k : Type*) [Field k] (h : A → ℤ) (n : ℤ) := Fiber k h (n-1)
def first (n : ℤ) : source k h n →ₗ[k] target k I d n :=
  ((unary u.f).comp (source k h n).subtype).codRestrict (target k I d n) fun x =>
    ((u.qi _).toCycle _ x.property).1

theorem first_apply (n : ℤ) (x : source k h n) :
    (u.first n x).val = unary u.f x.val := rfl

theorem closed (n : ℤ) (x : source k h n) :
    (model b d).c.d n (dg b d n (u.first n x)) = 0 := by
  apply (dg b d (n+1)).symm.injective
  apply Subtype.ext
  rw [d_symm, LinearEquiv.symm_apply_apply, map_zero, first_apply]
  exact ((u.qi _).toCycle _ x.property).2

def cycle (n : ℤ) : source k h n →ₗ[k] cycles (model b d).c n :=
  ((dg b d n).toLinearMap.comp (u.first n)).codRestrict
    (cycles (model b d).c n) (u.closed n)

def onClasses (n : ℤ) : source k h n →ₗ[k] H (model b d).c n :=
  (cls (model b d).c n).comp (u.cycle n)

theorem classes_iff (n : ℤ) (x : source k h n) (y : cycles (model b d).c n) :
    u.onClasses n x = cls (model b d).c n y ↔
      ∃ z ∈ target k I d (n-1), unary u.f x.val = ((dg b d n).symm y.val).val +
        unary (operations b d) z := by
  obtain ⟨n,rfl⟩ : ∃ t : ℤ, n=t+1 := ⟨n-1,by omega⟩
  change cls (model b d).c (n+1) (u.cycle (n+1) x) = cls (model b d).c (n+1) y ↔ _
  rw [cls_eq,boundary_at,add_sub_cancel_right]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨_,((dg b d n).symm z).property,?_⟩
    rw [← d_symm, hz, map_sub]
    change unary u.f x.val = _ + (((dg b d (n+1)).symm
      (dg b d (n+1) (u.first (n+1) x))) - _ : target k I d (n+1)).val
    rw [LinearEquiv.symm_apply_apply, Submodule.coe_sub, first_apply]
    abel
  · rintro ⟨z,hz,e⟩
    refine ⟨dg b d n ⟨z,hz⟩,?_⟩
    change _ = dg b d (n+1) (u.first (n+1) x) - y.val
    apply (dg b d (n+1)).symm.injective
    apply Subtype.ext
    rw [d_symm,map_sub,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
      Submodule.coe_sub,first_apply,e,add_sub_cancel_left]

theorem bijective (n : ℤ) : Function.Bijective (u.onClasses n) := by
  constructor
  · intro x y e
    have eq := (u.classes_iff n (x-y) 0).mp (by rw [map_sub,e,sub_self,map_zero])
    obtain ⟨z,hz,h₁⟩ := eq
    rw [Submodule.coe_zero, map_zero,Submodule.coe_zero,zero_add] at h₁
    exact sub_eq_zero.mp (Subtype.ext ((u.qi _).reflect _ (x-y).property z hz h₁))
  · intro y
    obtain ⟨y,rfl⟩ := (exacts (model b d).c n).mkQ_surjective y
    have dy : unary (operations b d) ((dg b d n).symm y.val).val = 0 := by
      rw [← d_symm, show (model b d).c.d n y.val=0 from y.property,map_zero]
      rfl
    obtain ⟨x,hx,z,hz,e⟩ := (u.qi _).onto _ ((dg b d n).symm y.val).property dy
    exact ⟨⟨x,hx⟩,(u.classes_iff _ _ y).mpr ⟨z,hz,e⟩⟩

def onH (n : ℤ) : source k h n ≃ₗ[k] H (model b d).c n :=
  LinearEquiv.ofBijective _ (u.bijective n)

end Arrow
#print axioms Arrow.classes_iff
#print axioms Arrow.onH
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
