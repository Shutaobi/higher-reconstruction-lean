import HigherReconstruction.DiagonalBRTVCWBoundedExterior

/-! The actual (9.1) carrier and signed transition for every bounded
coherent pair and every nonnegative target Ω-stage. A target term is a
tensor stage of the original term, with its degree displaced by t. It
is not replaced by a finitely generated complex of R-modules. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStage
open BoundedCoh (target target_eq castComponent)
open BoundedTheta (effectiveDegree)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

/-- A letter in either source or target has degree minus one. For an
arity p map of total degree q into Ω^t(B), this is its net displacement
in the original degrees of A and B. -/
def displaced (q : ℤ) (p : ℕ) : ℕ → ℤ
  | 0 => effectiveDegree q p
  | t+1 => effectiveDegree q p + Int.ofNat (t+1)

private theorem effective_eq (q : ℤ) (p : ℕ) : effectiveDegree q p = q - (p : ℤ) := by
  cases p with
  | zero => exact (sub_zero q).symm
  | succ p => rfl

theorem displaced_eq (q : ℤ) (p t : ℕ) :
    displaced q p t = q - (p : ℤ) + (t : ℤ) := by
  cases t with
  | zero => simp only [displaced, effective_eq, Nat.cast_zero, add_zero]
  | succ t =>
    simp only [displaced, effective_eq]
    rfl

abbrev idx (q : ℤ) (p t : ℕ) (i : ℤ) := target i (displaced q p t)

abbrev Carrier (A B : BoundedCoh R) (t : ℕ) (q : ℤ) :=
  ∀ (p : ℕ) (i : ℤ), stage k (A.term i) p →ₗ[k] stage k (B.term (idx q p t i)) t

/-- Stage zero is definitionally the true first Yoneda carrier, not
merely an isomorphic copy of a three-term window. -/
theorem carrier_zero (A B : BoundedCoh R) (q : ℤ) :
    Carrier k A B 0 q = BoundedTheta.Carrier k A B q := rfl

theorem transition_index (q : ℤ) (p t : ℕ) (i : ℤ) :
    idx q p t i = idx q (p+1) (t+1) i := by
  simp only [idx, target_eq, displaced_eq, Nat.cast_add, Nat.cast_one]
  omega

def stageCast (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    stage k (B.term (idx q p t i)) (t+1) →ₗ[k] stage k (B.term (idx q (p+1) (t+1) i)) (t+1) :=
  atStage k (M:=B.term (idx q p t i)) (N:=B.term (idx q (p+1) (t+1) i)) (t+1)
    (castComponent B (transition_index q p t i))

/-- Formula (9.1), in all total degrees. It annihilates the arity-zero
output and adds one left letter to the actual arity-p component. -/
def transitionStage (q : ℤ) (t : ℕ) (a : Carrier k A B t q) : Carrier k A B (t+1) q
  | 0, _ => 0
  | p+1, i => exteriorSign k q • (stageCast k B q p t i).comp
      (GenericRaw.prepend k (M:=A.term i) (N:=B.term (idx q p t i)) p t (a p i))

def transitionLinear (q : ℤ) (t : ℕ) : Carrier k A B t q →ₗ[k] Carrier k A B (t+1) q where
  toFun := transitionStage k q t
  map_add' a b := by
    funext p i
    cases p with
    | zero => simp only [transitionStage, Pi.add_apply, zero_add]
    | succ p => simp only [transitionStage, Pi.add_apply, map_add, LinearMap.comp_add, smul_add]
  map_smul' c a := by
    funext p i
    cases p with
    | zero => simp only [transitionStage, Pi.smul_apply, smul_zero]
    | succ p =>
      simp only [transitionStage, Pi.smul_apply, map_smul, LinearMap.comp_smul, smul_smul]
      rw [mul_comm (exteriorSign k q) c]
      rfl

theorem transition_read (q : ℤ) (t : ℕ) (a : Carrier k A B t q) (p : ℕ) (i : ℤ) (r : R)
    (x : stage k (A.term i) p) :
    transitionStage k (A:=A) (B:=B) q t a (p+1) i (GenericRaw.insert k (A.term i) p r x) =
      exteriorSign k q • stageCast k B q p t i
        (GenericRaw.insert k (B.term (idx q p t i)) t r (a p i x)) := by
  exact congrArg (fun v => exteriorSign k q • stageCast k B q p t i v)
    (GenericRaw.prepend_pure k (M:=A.term i) (N:=B.term (idx q p t i)) p t (a p i) r x)

#print axioms carrier_zero
#print axioms transition_index
#print axioms transitionLinear
#print axioms transition_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStage
end
