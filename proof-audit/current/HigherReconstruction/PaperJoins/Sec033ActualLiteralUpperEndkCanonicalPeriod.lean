import HigherReconstruction.PaperJoins.Sec033ActualStrictPeriodArrowFromLiteralPeriodElement
import HigherReconstruction.HHBarCharUpperSpan

/-! The same framed primitive probe Endk has its actual Laurent action.
Construct degreewise multiplication by u and u⁻¹ on the existing
homPart of actual Laurent-linear maps. All three DG compatibility laws
are derived, so no new structure on an unrelated endomorphism algebra
is supplied by the caller. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Upper
open HigherReconstruction.DiagonalRight HigherReconstruction.DiagonalTower
open HigherReconstruction.DiagonalCurved HigherReconstruction.DiagonalWeights
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalTensor
open HigherReconstruction.FormalDiagonalHessian
open scoped Classical
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
variable {k : Type v} [Field k] (φ : k →+* A) (U : Probe A p)
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

def literalLaurentPower33 (A : Type u) [CommRing A] (j : ℤ) : Periodic A :=
  AddMonoidAlgebra.single j 1

private theorem literalLaurentPower_mul33 (r s : ℤ) :
    literalLaurentPower33 A r*literalLaurentPower33 A s=literalLaurentPower33 A (r+s) := by
  rw [literalLaurentPower33,literalLaurentPower33,literalLaurentPower33,AddMonoidAlgebra.single_mul_single,one_mul]

private theorem probeLaurentScalar_grade33 {n a : ℤ} {x : U.space} {c : Periodic A}
    (hc : Mono a c) (hx : x∈U.obj.part n) : c • x∈U.obj.part (a+n) := by
  rw [U.frame.grade] at hx ⊢
  intro j
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  have h := hc.mul (hx j)
  simpa only [add_assoc] using h

private def literalProbeScale33 (s : ℤ) {n m : ℤ} (e : n+2*s=m)
    (x : (Endk φ U).c.X n) : (Endk φ U).c.X m :=
  ⟨literalLaurentPower33 A s • x.val,by
    intro t z hz
    change literalLaurentPower33 A s • x.val z∈U.obj.part (t+m)
    have h := probeLaurentScalar_grade33 U
      (Mono.single (1:A) s (rfl : 2*s=2*s)) (x.property t z hz)
    rwa [show 2*s+(t+n)=t+m by omega] at h⟩

def literalProbePeriodUp33 (n : ℤ) : (Endk φ U).c.X n ≃ₗ[k] (Endk φ U).c.X (n+2) where
  toFun := literalProbeScale33 φ U 1 (by ring)
  invFun := literalProbeScale33 φ U (-1) (by ring)
  left_inv x := by
    apply Subtype.ext
    change literalLaurentPower33 A (-1) • (literalLaurentPower33 A 1 • x.val)=x.val
    rw [smul_smul,literalLaurentPower_mul33]
    rw [show (-1:ℤ)+1=0 by decide,show literalLaurentPower33 A 0=1 from rfl,one_smul]
  right_inv x := by
    apply Subtype.ext
    change literalLaurentPower33 A 1 • (literalLaurentPower33 A (-1) • x.val)=x.val
    rw [smul_smul,literalLaurentPower_mul33]
    rw [show (1:ℤ)+(-1)=0 by decide,show literalLaurentPower33 A 0=1 from rfl,one_smul]
  map_add' x y := by
    apply Subtype.ext
    change literalLaurentPower33 A 1 • (x.val+y.val)=
      literalLaurentPower33 A 1 • x.val+literalLaurentPower33 A 1 • y.val
    exact smul_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change literalLaurentPower33 A 1 • ((φ c) • x.val z)=
      (φ c) • (literalLaurentPower33 A 1 • x.val z)
    rw [←IsScalarTower.algebraMap_smul (Periodic A) (φ c),
      ←IsScalarTower.algebraMap_smul (Periodic A) (φ c)]
    exact smul_comm _ _ _

theorem literalProbePeriodUp_value33 (n : ℤ) (x : (Endk φ U).c.X n) :
    (literalProbePeriodUp33 φ U n x).val=literalLaurentPower33 A 1 • x.val := rfl

private theorem literalProbeVal_heq33 {n m : ℤ} (e : n=m)
    {x : (Endk φ U).c.X n} {y : (Endk φ U).c.X m}
    (h : x.val=y.val) : HEq x y := by
  subst m
  exact heq_of_eq (Subtype.ext h)

private theorem literalProbePeriodCommute33 (n : ℤ) (x : (Endk φ U).c.X n) :
    HEq ((Endk φ U).c.d (n+2) (literalProbePeriodUp33 φ U n x))
      (literalProbePeriodUp33 φ U (n+1) ((Endk φ U).c.d n x)) := by
  apply literalProbeVal_heq33 φ U (show n+2+1=n+1+2 by omega)
  apply LinearMap.ext
  intro z
  change ((hom U.obj U.obj).d (n+2) (literalProbePeriodUp33 φ U n x)).val z =
    literalLaurentPower33 A 1 • ((hom U.obj U.obj).d n x).val z
  rw [hom_apply,hom_apply,literalProbePeriodUp_value33]
  simp only [LinearMap.smul_apply,map_smul,smul_sub]
  unfold twist
  rw [show (n+2)%2=n%2 by omega]
  split <;> simp only [smul_neg]

private theorem literalProbePeriodMulLeft33 (a b : ℤ)
    (x : (Endk φ U).c.X a) (y : (Endk φ U).c.X b) :
    HEq ((Endk φ U).m (rfl : (a+2)+b=(a+2)+b) (literalProbePeriodUp33 φ U a x) y)
      (literalProbePeriodUp33 φ U (a+b) ((Endk φ U).m (rfl : a+b=a+b) x y)) := by
  apply literalProbeVal_heq33 φ U (show a+2+b=a+b+2 by omega)
  apply LinearMap.ext
  intro z
  rfl

private theorem literalProbePeriodMulRight33 (a b : ℤ)
    (x : (Endk φ U).c.X a) (y : (Endk φ U).c.X b) :
    HEq ((Endk φ U).m (rfl : a+(b+2)=a+(b+2)) x (literalProbePeriodUp33 φ U b y))
      (literalProbePeriodUp33 φ U (a+b) ((Endk φ U).m (rfl : a+b=a+b) x y)) := by
  apply literalProbeVal_heq33 φ U (show a+(b+2)=(a+b)+2 by omega)
  apply LinearMap.ext
  intro z
  change x.val (literalLaurentPower33 A 1 • y.val z)=literalLaurentPower33 A 1 • x.val (y.val z)
  exact map_smul x.val _ _

def literalProbePeriodicDG33 : ActualPeriodicDG33 (Endk φ U) where
  period := {up := literalProbePeriodUp33 φ U, commute := literalProbePeriodCommute33 φ U}
  mul_left := literalProbePeriodMulLeft33 φ U
  mul_right := literalProbePeriodMulRight33 φ U

theorem literalProbePeriodElement_apply33 (x : U.space) :
    (actualPeriodElement33 (literalProbePeriodicDG33 φ U)).val x =
      literalLaurentPower33 A 1 • x := rfl

#print axioms literalProbePeriodUp33
#print axioms literalProbePeriodUp_value33
#print axioms literalProbePeriodicDG33
#print axioms literalProbePeriodElement_apply33
end HigherReconstruction.Characteristic.Upper
