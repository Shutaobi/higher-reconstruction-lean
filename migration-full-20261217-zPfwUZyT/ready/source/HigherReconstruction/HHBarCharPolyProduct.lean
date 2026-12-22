import HigherReconstruction.HHBarCharPolyQuasi

/-! k[t]-bilinear compositions on both sides of the quasi-isomorphisms. -/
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

open Polys

variable {p q r m : ℤ}

theorem good_one (S : Finset I) : (1 : ordinary k I) ∈ good k S 0 := by
  refine ⟨(unitB (k:=k) (I:=I) 0).property,?_⟩
  intro i _
  exact ⟨by rw [cut,delta_apply,map_one,mul_one,one_mul,sub_self],map_one _⟩

omit [Fintype I] [DecidableEq I] in
theorem poly_mul {x y : k → ordinary k I} (a : Poly x) (b : Poly y) : Poly (x*y) := by
  obtain ⟨p,rfl⟩ := a
  induction p using PolynomialModule.induction_linear with
  | zero => rw [map_zero,zero_mul]; exact Poly.zero
  | add p q hp hq => rw [map_add,add_mul]; exact hp.add hq
  | single i z =>
    have he : sections k (ordinary k I) (PolynomialModule.single k i z) * y =
        (Polynomial.X ^ i : Polynomial k) • (fun t => z * y t) := by
      funext t
      rw [Pi.mul_apply,apply_sections,PolynomialModule.eval_single,Polys.scalar,
        Polynomial.eval_pow,Polynomial.eval_X,coeff_smul,smul_mul_assoc,coeff_smul]
    rw [he]
    exact (b.left (overK (LinearMap.mulLeft (Target k I) z))).smul _

def pmul (S : Finset I) (e : p+q=n) :
    polySpace k S p →ₗ[Polynomial k] polySpace k S q →ₗ[Polynomial k] polySpace k S n where
  toFun x := {
    toFun y := ⟨x.val*y.val,poly_mul x.property.1 y.property.1,fun t =>
      e ▸ good_mul (x.property.2 t) (y.property.2 t)⟩
    map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
    map_smul' r y := Subtype.ext (funext fun t =>
      mul_smul_comm (parameter I (r.eval t)) (x.val t) (y.val t)) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (add_mul x.val y.val z.val)
  map_smul' r x := LinearMap.ext fun z =>
    Subtype.ext (funext fun t => smul_mul_assoc (parameter I (r.eval t)) (x.val t) (z.val t))

def punit (k : Type*) [Field k] (S : Finset I) : polySpace k S 0 :=
  ⟨1,Poly.const 1,fun _ => good_one S⟩

theorem pmul_assoc (S : Finset I) (e : p+q=n) (d : n+r=m)
    (x : polySpace k S p) (y : polySpace k S q) (z : polySpace k S r) :
    pmul S d (pmul S e x y) z = pmul S (show p+(q+r)=m by omega) x (pmul S rfl y z) :=
  Subtype.ext (mul_assoc x.val y.val z.val)

theorem pmul_unit (S : Finset I) (x : polySpace k S p) :
    pmul S (zero_add p) (punit k S) x = x ∧ pmul S (add_zero p) x (punit k S) = x :=
  ⟨Subtype.ext (one_mul x.val),Subtype.ext (mul_one x.val)⟩

namespace Omission
variable (M : Omission T b) [CharZero k] (S : Finset I) (h : S ⊆ T)
    (i j l : Bool)

def pSource : DiagonalRight.Source.{u,max u v,0} (Polynomial k) where
  Obj := Bool
  arrows i j := M.morphisms i j S h
  unit _ := punit k S
  mul _ _ x y := pmul S rfl x y

theorem pleibniz (e : p+q=n) (x : polySpace k S p) (y : polySpace k S q) :
    (M.morphisms i l S h).d n (pmul S e x y) =
    pmul S (show p+1+q=n+1 by omega) ((M.morphisms j l S h).d p x) y +
    twist p (pmul S (show p+(q+1)=n+1 by omega) x ((M.morphisms i j S h).d q y)) := by
  apply Subtype.ext
  funext t
  change mixed (M.W.T (parameter I (time l t))) (M.W.T (parameter I (time i t)))
    (x.val t * y.val t) = _
  rw [M.W.leibniz _ (parameter I (time j t)),parity_twist p _ (x.property.2 t).1]
  unfold twist
  split
  · rfl
  · rw [Point.negmul]; rfl

theorem punit_closed : (M.morphisms i i S h).d 0 (punit k S) = 0 := by
  apply Subtype.ext
  funext t
  change mixed (M.W.T (parameter I (time i t))) (M.W.T (parameter I (time i t))) 1 = 0
  rw [mixed_apply,map_one,mul_one,one_mul,sub_self]

theorem included_product (e : p+q=n) (x : polySpace k T p) (y : polySpace k T q) :
    (M.includeP i l).app n (pmul T e x y) =
    pmul ∅ e ((M.includeP j l).app p x) ((M.includeP i j).app q y) := rfl

theorem included_unit : (M.includeP i i).app 0 (punit k T) = punit k ∅ := rfl

#print axioms pmul
#print axioms pleibniz
#print axioms included_product
#print axioms punit_closed
end Omission
end Axis
end HigherReconstruction.Characteristic.K
