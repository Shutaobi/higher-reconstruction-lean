import HigherReconstruction.DiagonalBRTVBoundedHomUnit
import HigherReconstruction.DiagonalBRTVSYStalkRep

/-! The actual arity-zero internal differential on all k-linear rows
of the native bounded complexes, in degrees -1, 0, 1. The terms need
not be finite over k. This concerns only the internal part, not the
normalized exterior differential or the full Yoneda H^0 category. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedArityZeroInternal
open BoundedCoh (Homogeneous target target_eq castComponent delta delta_zero_app)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

abbrev Term0 (A : BoundedCoh R) (i : ℤ) := stage k (A.term i) 0

abbrev Minus0 (A B : BoundedCoh R) :=
  ∀ i : ℤ, Term0 k A i →ₗ[k] Term0 k B (target i (-1))

abbrev Zero0 (A B : BoundedCoh R) :=
  ∀ i : ℤ, Term0 k A i →ₗ[k] Term0 k B i

abbrev Plus0 (A B : BoundedCoh R) :=
  ∀ i : ℤ, Term0 k A i →ₗ[k] Term0 k B (i+1)

def termD (A : BoundedCoh R) (i : ℤ) : Term0 k A i →ₗ[k] Term0 k A (i+1) :=
  atZero k (M:=A.term i) (N:=A.term (i+1)) (A.cochain.d i)

def termCast (A : BoundedCoh R) {i j : ℤ} (h : i=j) : Term0 k A i →ₗ[k] Term0 k A j :=
  atZero k (M:=A.term i) (N:=A.term j) (castComponent A h)

theorem termD_sq (A : BoundedCoh R) (i : ℤ) (x : Term0 k A i) :
    termD k A (i+1) (termD k A i x) = 0 :=
  A.cochain.dd i x

private theorem termD_cast (A : BoundedCoh R) {i j : ℤ} (h : i=j) (x : Term0 k A i) :
    termD k A j (termCast k A h x) =
      termCast k A (congrArg (fun n : ℤ => n+1) h) (termD k A i x) := by
  cases h
  rfl

private theorem negPost (i : ℤ) : target i (-1) + 1 = i := by
  rw [target_eq]
  omega

private theorem negPre (i : ℤ) : target (i+1) (-1) = i := by
  rw [target_eq]
  omega

variable {A B : BoundedCoh R}

/-- The sign at total degree -1 and arity zero gives a sum. -/
def dMinus0 (h : Minus0 k A B) : Zero0 k A B := fun i =>
  (termCast k B (negPost i)).comp ((termD k B (target i (-1))).comp (h i)) +
  (termCast k B (negPre i)).comp ((h (i+1)).comp (termD k A i))

/-- The sign at total degree zero and arity zero gives a difference. -/
def dZero0 (f : Zero0 k A B) : Plus0 k A B := fun i =>
  (termD k B i).comp (f i) - (f (i+1)).comp (termD k A i)

/-- The arity-zero internal square on arbitrary k-linear families,
rather than only on restrictions of R-linear homotopies. -/
theorem arity_zero_internal_square (h : Minus0 k A B) :
    dZero0 k (A:=A) (B:=B) (dMinus0 k (A:=A) (B:=B) h) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [dZero0, dMinus0, Pi.zero_apply, LinearMap.zero_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.add_apply, map_add, termD_cast, termD_sq, map_zero]
  <;> abel

def forgetMinus (h : Homogeneous A B (-1)) : Minus0 k A B := fun i =>
  atZero k (M:=A.term i) (N:=B.term (target i (-1))) (h i)

def forgetZero (f : Homogeneous A B 0) : Zero0 k A B := fun i =>
  atZero k (M:=A.term i) (N:=B.term i) (f i)

/-- On actual R-linear homotopies, this is exactly the signed arity-zero
homotopy boundary from the preceding calculation. -/
theorem dMinus0_forget (h : Homogeneous A B (-1)) (i : ℤ) :
    dMinus0 k (A:=A) (B:=B) (forgetMinus k (A:=A) (B:=B) h) i =
      atZero k (M:=A.term i) (N:=B.term i) (delta (-1) h i) := by
  apply LinearMap.ext
  intro x
  change
    (castComponent B (negPost i)) (B.cochain.d (target i (-1)) (h i x)) +
        (castComponent B (negPre i)) (h (i+1) (A.cochain.d i x)) =
      (castComponent B (negPost i)) (B.cochain.d (target i (-1)) (h i x)) -
        (-1 : R) • (castComponent B (negPre i)) (h (i+1) (A.cochain.d i x))
  rw [neg_one_smul, sub_neg_eq_add]

theorem dZero0_forget (f : Homogeneous A B 0) (i : ℤ) :
    dZero0 k (A:=A) (B:=B) (forgetZero k (A:=A) (B:=B) f) i =
      atZero k (M:=A.term i) (N:=B.term (i+1)) (delta 0 f i) :=
  LinearMap.ext fun x => (delta_zero_app f i x).symm

#print axioms termD_sq
#print axioms arity_zero_internal_square
#print axioms dMinus0_forget
#print axioms dZero0_forget
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedArityZeroInternal
end
