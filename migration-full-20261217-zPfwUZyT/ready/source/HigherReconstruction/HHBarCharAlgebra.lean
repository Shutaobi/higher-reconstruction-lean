import HigherReconstruction.HHBarCharPresentation
import HigherReconstruction.HHBarCharPolyProduct

/-!
A unital map of honest dg algebras.  The small algebra lives on the
actual spaces of homogeneous operators, not on a list of generators.
-/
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

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

variable [CharZero k] (ad : Adapted T b)

abbrev complex :=
  Strata.chain (overK (delta (D b)))
    (fun x => delta_sq (row k I) (column b) x)
    (space k T) (fun _ _ hx => d_good ad hx)

def times (e : p+q=n) : space k T p →ₗ[k] space k T q →ₗ[k] space k T n where
  toFun x := {
    toFun y := ⟨x.val*y.val,e ▸ good_mul (m:=q) (n:=p) (S:=T) x.property y.property⟩
    map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
    map_smul' a y := Subtype.ext (mul_smul_comm (parameter I a) x.val y.val) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (add_mul x.val y.val z.val)
  map_smul' a x := LinearMap.ext fun z =>
    Subtype.ext (smul_mul_assoc (parameter I a) x.val z.val)

def algebra : DiagonalDGA.Algebra.{u,max u v} k where
  c := complex ad
  u := ⟨1,good_one _⟩
  m := times
  du := Subtype.ext (by
    change delta (D b) 1 = 0
    rw [delta_apply,map_one,one_mul,mul_one,sub_self])
  unit x := ⟨Subtype.ext (one_mul x.val),Subtype.ext (mul_one x.val)⟩
  assoc _ _ x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  leibniz {p q n} e x y := by
    apply Subtype.ext
    change delta (D b) (x.val*y.val) = _
    rw [delta_mul,parity_twist p x.val x.property.1]
    unfold DiagonalWeights.twist
    split <;> rfl

def incl : Morphism (RingHom.id k) (algebra ad) (ordinaryAlgebra b) where
  f := {
    app _ := {
      toFun x := ⟨x.val,x.property.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    comm _ _ := rfl }
  one := rfl
  mul _ _ _ := rfl

theorem incl_inj (p : ℤ) : Function.Injective ((incl ad).f.app p) := by
  intro x y e
  exact Subtype.ext (congrArg (fun z : (ordinaryK b).X p => z.val) e)

set_option maxHeartbeats 2000000 in
theorem incl_quasi : Quasi (incl ad).f := by
  have e : ∀ x : ordinary k I, (zero_twist ad).df 0 0 x = delta (D b) x := by
    intro x
    change mixed (D b + parameter I (0:k) • (0 : ordinary k I))
      (D b + parameter I (0:k) • (0 : ordinary k I)) x = _
    rw [smul_zero,add_zero,mixed_apply,delta_apply]
  constructor
  · intro m x hx
    have hd : delta (D b) x.val = 0 := congrArg Subtype.val hx
    obtain ⟨u,hu,q⟩ := (zero_twist ad).normal 0 0 _ x.property
      (by rw [e,hd]; exact (good k T _).zero_mem)
    rw [e] at q
    rw [add_sub_cancel_right] at hu
    refine ⟨⟨_,q⟩,Subtype.ext ?_,⟨u,hu⟩,Subtype.ext (sub_add_cancel _ _)⟩
    change delta (D b) (x.val - delta (D b) u) = 0
    rw [map_sub,hd,D_eq,delta_sq,sub_zero]
  · rintro m x _ ⟨z,hz⟩
    have hd : delta (D b) z.val = x.val := congrArg Subtype.val hz
    obtain ⟨u,_,q⟩ := (zero_twist ad).normal 0 0 _ z.property (by rw [e,hd]; exact x.property)
    rw [e] at q
    refine ⟨⟨_,q⟩,Subtype.ext ?_⟩
    change delta (D b) (z.val - delta (D b) u) = x.val
    rw [map_sub,hd,D_eq,delta_sq,sub_zero]

#print axioms algebra
#print axioms incl
#print axioms incl_quasi
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
