import HigherReconstruction.DiagonalBRTVCWBoundedTheta
import HigherReconstruction.DiagonalBRTVSYStalkGenericZeroIngress

/-! The exterior part of Chen--Wang §7.1 on the full first Yoneda
carrier on all native bounded coherent complexes. The normalized
coface is the existing arbitrary-(p,t) coface with t=0, on the literal
coherent terms; its remaining coefficient is the total sign (-1)^q. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedExterior
open DiagonalTower (Chain)
open BoundedCoh (target target_eq castComponent)
open BoundedTheta (Carrier thetaChain thetaHomogeneous_positive effectiveDegree)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem effective_eq (q : ℤ) (p : ℕ) : effectiveDegree q p = q - (p : ℤ) := by
  cases p with
  | zero => exact (sub_zero q).symm
  | succ p => rfl

theorem exteriorIndex (q : ℤ) (p : ℕ) (i : ℤ) :
    target i (effectiveDegree q p) = target i (effectiveDegree (q+1) (p+1)) := by
  simp only [target_eq, effective_eq]
  omega

def exteriorSign (q : ℤ) : k := if q % 2 = 0 then 1 else -1

def exteriorCast (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    stage k (B.term (target i (effectiveDegree q p))) 0 →ₗ[k]
      stage k (B.term (target i (effectiveDegree (q+1) (p+1)))) 0 :=
  atZero k (castComponent B (exteriorIndex q p i))

/-- At arity zero there is no incoming exterior component. At arity
p+1 the existing real coface acts on precisely the arity p row. -/
def exterior (q : ℤ) (a : Carrier k A B q) : Carrier k A B (q+1)
  | 0, _ => 0
  | p+1, i => exteriorSign k q • (exteriorCast k B q p i).comp
      (GenericTensorDescend.coface k R (A.term i)
        (N:=B.term (target i (effectiveDegree q p))) p 0 (a p i))

def differential (q : ℤ) : Carrier k A B q →ₗ[k] Carrier k A B (q+1) where
  toFun := exterior k q
  map_add' a b := by
    funext p i
    cases p with
    | zero => simp only [exterior, Pi.add_apply, zero_add]
    | succ p => simp only [exterior, Pi.add_apply, map_add, LinearMap.comp_add, smul_add]
  map_smul' c a := by
    funext p i
    cases p with
    | zero => simp only [exterior, Pi.smul_apply, smul_zero]
    | succ p =>
      simp only [exterior, Pi.smul_apply, map_smul, LinearMap.comp_smul, smul_smul]
      rw [mul_comm (exteriorSign k q) c]
      rfl

theorem exterior_zero_one (a : Carrier k A B 0) (i : ℤ) :
    exterior k (A:=A) (B:=B) 0 a 1 i =
      outgoingZero k (M:=A.term i) (N:=B.term i) (a 0 i) := by
  change (1 : k) • (exteriorCast k B 0 0 i).comp
    (GenericTransition.dZero k (A.term i) (N:=B.term i) 0 (a 0 i)) = _
  rw [one_smul, GenericZeroIngress.dZero_start]
  exact LinearMap.ext fun _ => rfl

/-- The entire exterior differential, not just one face, vanishes on
the actual degree-zero chain Theta. Only the first face could survive,
and it is the verified commutator of an R-linear map. -/
theorem thetaChain_exterior_zero (f : Chain A.cochain B.cochain) :
    exterior k (A:=A) (B:=B) 0 (thetaChain k (A:=A) (B:=B) f) = 0 := by
  funext p i
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero =>
      rw [exterior_zero_one]
      exact first_closed k (M:=A.term i) (N:=B.term i) (f.app i)
    | succ p =>
      simp only [exterior, thetaChain, thetaHomogeneous_positive, map_zero,
        LinearMap.comp_zero, smul_zero, Pi.zero_apply]

#print axioms exteriorIndex
#print axioms differential
#print axioms exterior_zero_one
#print axioms thetaChain_exterior_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedExterior
end
