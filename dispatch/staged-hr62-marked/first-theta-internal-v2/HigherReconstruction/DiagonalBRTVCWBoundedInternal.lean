import HigherReconstruction.DiagonalBRTVCWBoundedTheta
import HigherReconstruction.DiagonalBRTVCWBoundedSourceTensor

/-! The actual full arity-preserving internal differential from
Chen--Wang §7.1 on all native bounded objects. The sign uses q-p,
equivalently the paper's q+p. The exterior combining differential and
the two parts' mixed cancellation are separate. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedInternal
open DiagonalTower (Chain)
open BoundedTheta (Carrier effectiveDegree thetaChain thetaHomogeneous thetaHomogeneous_positive)
open BoundedSourceTensor (sourceD)
open BoundedCoh (target target_eq castComponent)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem effective_eq (q : ℤ) (p : ℕ) : effectiveDegree q p = q - (p : ℤ) := by
  cases p with
  | zero => exact (sub_zero q).symm
  | succ p => rfl

private theorem effective_succ (q : ℤ) (p : ℕ) :
    effectiveDegree (q+1) p = effectiveDegree q p + 1 := by
  simp only [effective_eq]
  omega

private theorem postIndex (q : ℤ) (p : ℕ) (i : ℤ) :
    target i (effectiveDegree q p) + 1 = target i (effectiveDegree (q+1) p) := by
  simp only [target_eq, effective_succ]
  omega

private theorem preIndex (q : ℤ) (p : ℕ) (i : ℤ) :
    target (i+1) (effectiveDegree q p) = target i (effectiveDegree (q+1) p) := by
  simp only [target_eq, effective_succ]
  omega

def internalSign (q : ℤ) (p : ℕ) : k := if effectiveDegree q p % 2 = 0 then 1 else -1

theorem internalSign_exact (q : ℤ) (p : ℕ) :
    internalSign k q p = (if (q + (p : ℤ)) % 2 = 0 then 1 else -1) := by
  have h : effectiveDegree q p % 2 = (q + (p : ℤ)) % 2 := by
    rw [effective_eq]
    omega
  rw [internalSign, h]

def postD (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    stage k (B.term (target i (effectiveDegree q p))) 0 →ₗ[k]
      stage k (B.term (target i (effectiveDegree (q+1) p))) 0 :=
  atZero k ((castComponent B (postIndex q p i)).comp (B.cochain.d (target i (effectiveDegree q p))))

def preCast (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    stage k (B.term (target (i+1) (effectiveDegree q p))) 0 →ₗ[k]
      stage k (B.term (target i (effectiveDegree (q+1) p))) 0 :=
  atZero k (castComponent B (preIndex q p i))

/-- No change of arity, and the actual unsigned source map with p
literal reduced tensor factors. -/
def internal (q : ℤ) (a : Carrier k A B q) : Carrier k A B (q+1) := fun p i =>
  (postD k B q p i).comp (a p i) -
    internalSign k q p • (preCast k B q p i).comp ((a p (i+1)).comp (sourceD k A p i))

theorem internal_apply (q : ℤ) (a : Carrier k A B q) (p : ℕ) (i : ℤ)
    (x : stage k (A.term i) p) :
    internal k (A:=A) (B:=B) q a p i x =
      postD k B q p i (a p i x) -
        internalSign k q p • preCast k B q p i (a p (i+1) (sourceD k A p i x)) := rfl

def differential (q : ℤ) : Carrier k A B q →ₗ[k] Carrier k A B (q+1) where
  toFun := internal k q
  map_add' a b := by
    funext p i
    apply LinearMap.ext
    intro x
    simp only [internal_apply, Pi.add_apply, LinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' c a := by
    funext p i
    apply LinearMap.ext
    intro x
    simp only [internal_apply, Pi.smul_apply, LinearMap.smul_apply, map_smul, smul_sub, smul_smul]
    rw [mul_comm (internalSign k q p) c]
    rfl

/-- The genuine arity-zero inclusion of an actual chain map is closed
for the internal part on every arity, not just on its chosen row. -/
theorem thetaChain_internal_zero (f : Chain A.cochain B.cochain) :
    internal k (A:=A) (B:=B) 0 (thetaChain k (A:=A) (B:=B) f) = 0 := by
  funext p i
  cases p with
  | zero =>
    apply LinearMap.ext
    intro x
    change (show stage k (B.term (i+1)) 0 from B.cochain.d i (f.app i x)) -
      (1 : k) • (show stage k (B.term (i+1)) 0 from f.app (i+1) (A.cochain.d i x)) = 0
    rw [one_smul]
    exact sub_eq_zero.mpr (f.comm i x)
  | succ p =>
    simp only [internal, thetaChain, thetaHomogeneous_positive, LinearMap.comp_zero,
      LinearMap.zero_comp, smul_zero, sub_zero, Pi.zero_apply]

#print axioms internalSign_exact
#print axioms internal_apply
#print axioms differential
#print axioms thetaChain_internal_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedInternal
end
