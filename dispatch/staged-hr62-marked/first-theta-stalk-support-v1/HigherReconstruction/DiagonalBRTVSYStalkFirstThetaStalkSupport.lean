import HigherReconstruction.DiagonalBRTVCWBoundedTheta
import HigherReconstruction.DiagonalBRTVSYStalkFirstTheta

/-! The actual full first Yoneda carrier on the original bounded stalks:
the source degree is necessarily zero and a row of total degree q can
only have arity q. This is a support computation in the original
carrier, not a replacement of the full bounded functor by a window. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstThetaStalkSupport
open scoped TensorProduct
open DiagonalTower (Chain)
open BoundedTheta (effectiveDegree)
open StalkBounded (object)
open BoundedCoh (target target_eq)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

abbrev Carrier (M N : Coh R) (q : ℤ) := BoundedTheta.Carrier k (object M) (object N) q

private theorem effectiveDegree_eq (q : ℤ) (p : ℕ) :
    effectiveDegree q p = q - (p : ℤ) := by
  cases p with
  | zero => exact (sub_zero q).symm
  | succ p => rfl

private theorem stage_zero_of_base {X : Coh R} (hz : ∀ x : X.M, x = 0) :
    ∀ (p : ℕ) (x : stage k X p), x = 0
  | 0, x => hz x
  | p+1, x => by
    change (x : Reduced k R ⊗[k] stage k X p) = 0
    refine TensorProduct.induction_on x rfl ?_ ?_
    · intro a y
      rw [stage_zero_of_base hz p y, TensorProduct.tmul_zero]
    · intro a b ha hb
      rw [ha, hb, zero_add]

private theorem stage_zero_of_stalk (X : Coh R) (i : ℤ) (hi : i ≠ 0) (p : ℕ)
    (x : stage k ((object X).term i) p) : x = 0 := by
  letI : Subsingleton ((object X).term i).M := StalkComplex.nonzero_degree_trivial X i hi
  exact stage_zero_of_base k (fun y => Subsingleton.elim y 0) p x

theorem wrong_position_zero {q : ℤ} (a : Carrier k M N q) (p : ℕ) (i : ℤ)
    (h : i ≠ 0 ∨ q ≠ (p : ℤ)) : a p i = 0 := by
  apply LinearMap.ext
  intro x
  by_cases hi : i = 0
  · subst i
    have hp : q ≠ (p : ℤ) := h.resolve_left (fun hn => hn rfl)
    have ht : target 0 (effectiveDegree q p) ≠ 0 := by
      rw [target_eq, zero_add, effectiveDegree_eq]
      exact sub_ne_zero.mpr hp
    letI : Subsingleton (stage k ((object N).term (target 0 (effectiveDegree q p))) 0) :=
      StalkComplex.nonzero_degree_trivial N _ ht
    exact Subsingleton.elim _ _
  · change a p i x = 0
    rw [stage_zero_of_stalk k M i hi p x, map_zero]

theorem negative_zero {q : ℤ} (hq : q < 0) (a : Carrier k M N q) : a = 0 := by
  funext p i
  exact wrong_position_zero k a p i (Or.inr (by omega))

theorem degreeZero_ext {a b : Carrier k M N 0} (h : a 0 0 = b 0 0) : a = b := by
  funext p i
  by_cases hi : i = 0
  · subst i
    by_cases hp : p = 0
    · subst p
      exact h
    · have hz : 0 ≠ (p : ℤ) := by omega
      rw [wrong_position_zero k a p 0 (Or.inr hz), wrong_position_zero k b p 0 (Or.inr hz)]
  · rw [wrong_position_zero k a p i (Or.inl hi), wrong_position_zero k b p i (Or.inl hi)]

theorem degreeOne_ext {a b : Carrier k M N 1} (h : a 1 0 = b 1 0) : a = b := by
  funext p i
  by_cases hi : i = 0
  · subst i
    by_cases hp : p = 1
    · subst p
      exact h
    · have hz : 1 ≠ (p : ℤ) := by omega
      rw [wrong_position_zero k a p 0 (Or.inr hz), wrong_position_zero k b p 0 (Or.inr hz)]
  · rw [wrong_position_zero k a p i (Or.inl hi), wrong_position_zero k b p i (Or.inl hi)]

private def extendZero (a : Row k M N 0) : Carrier k M N 0
  | 0, .ofNat 0 => a
  | _, _ => 0

private def extendOne (a : FaceOne k M N) : Carrier k M N 1
  | 1, .ofNat 0 => a
  | _, _ => 0

def degreeZeroEquiv (M N : Coh R) : Carrier k M N 0 ≃ₗ[k] Row k M N 0 where
  toFun a := a 0 0
  invFun := extendZero k
  left_inv _ := degreeZero_ext k rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def degreeOneEquiv (M N : Coh R) : Carrier k M N 1 ≃ₗ[k] FaceOne k M N where
  toFun a := a 1 0
  invFun := extendOne k
  left_inv _ := degreeOne_ext k rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The internal differential on single degree-zero stalks is zero.
The only possible component of their first differential is therefore
the original (7.1) face, now written in the full carrier. -/
def differentialZero (M N : Coh R) : Carrier k M N 0 →ₗ[k] Carrier k M N 1 :=
  (degreeOneEquiv k M N).symm.toLinearMap.comp
    ((outgoingZero k (M:=M) (N:=N)).comp (degreeZeroEquiv k M N).toLinearMap)

theorem differentialZero_read (a : Carrier k M N 0) :
    differentialZero k M N a 1 0 = outgoingZero k (M:=M) (N:=N) (a 0 0) := rfl

theorem differentialZero_closed (a : Carrier k M N 0) :
    differentialZero k M N a = 0 ↔ a 0 0 ∈ LinearMap.ker (outgoingZero k (M:=M) (N:=N)) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact congrFun (congrFun h 1) 0
  · intro h
    exact degreeOne_ext k h

theorem differential_from_minus_one_zero
    (d : Carrier k M N (-1) →ₗ[k] Carrier k M N 0) : d = 0 := by
  apply LinearMap.ext
  intro a
  rw [negative_zero k (by omega : (-1 : ℤ) < 0) a, map_zero, LinearMap.zero_apply]

theorem boundedTheta_read (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    BoundedTheta.thetaChain k (A:=object M) (B:=object N) f 0 0 =
      (FirstTheta.thetaChain k f).val := rfl

#print axioms negative_zero
#print axioms degreeZeroEquiv
#print axioms degreeOneEquiv
#print axioms differentialZero_read
#print axioms differentialZero_closed
#print axioms differential_from_minus_one_zero
#print axioms boundedTheta_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstThetaStalkSupport
end
