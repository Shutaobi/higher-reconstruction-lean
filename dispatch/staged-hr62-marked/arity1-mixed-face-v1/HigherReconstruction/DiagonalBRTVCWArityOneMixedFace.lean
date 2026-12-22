import HigherReconstruction.DiagonalBRTVCWArityZeroInternal
import HigherReconstruction.DiagonalBRTVSYStalkClosedSmall

/-! The one-letter mixed part of the normalized Chen--Wang square on an
arity-zero cochain of total degree -1. This is the actual
delta_ex delta_in + delta_in delta_ex computation on bounded complexes:
the exterior sign changes from -face to +face, and at arity one and
total degree zero the internal differential is a sum. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedArityOneMixed
open scoped TensorProduct
open BoundedCoh (target target_eq castComponent)
open BoundedArityZeroInternal (Term0 Minus0 Zero0 termD termCast dMinus0)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

abbrev OneZero (A B : BoundedCoh R) :=
  ∀ i : ℤ, stage k (A.term i) 1 →ₗ[k] Term0 k B (target i (-1))

abbrev OnePlus (A B : BoundedCoh R) :=
  ∀ i : ℤ, stage k (A.term i) 1 →ₗ[k] Term0 k B i

private theorem postIndex (i : ℤ) : target i (-1) + 1 = i := by
  rw [target_eq]
  omega

private theorem preIndex (i : ℤ) : target (i+1) (-1) = i := by
  rw [target_eq]
  omega

/-- Id on the sole reduced letter, the actual source d in its second
tensor factor. Its sign is accounted for in the Hom differential. -/
def sourceOneD (A : BoundedCoh R) (i : ℤ) :
    stage k (A.term i) 1 →ₗ[k] stage k (A.term (i+1)) 1 :=
  TensorProduct.map (LinearMap.id : Reduced k R →ₗ[k] Reduced k R) (termD k A i)

theorem sourceOneD_pure (A : BoundedCoh R) (i : ℤ)
    (a : Reduced k R) (x : Term0 k A i) :
    sourceOneD k A i (a ⊗ₜ[k] x) = a ⊗ₜ[k] termD k A i x := by
  simp only [sourceOneD, TensorProduct.map_tmul, LinearMap.id_apply]

private def postD (B : BoundedCoh R) (i : ℤ) :
    Term0 k B (target i (-1)) →ₗ[k] Term0 k B i :=
  (termCast k B (postIndex i)).comp (termD k B (target i (-1)))

private def preCast (B : BoundedCoh R) (i : ℤ) :
    Term0 k B (target (i+1) (-1)) →ₗ[k] Term0 k B i :=
  termCast k B (preIndex i)

variable {A B : BoundedCoh R}

def exMinus0 (h : Minus0 k A B) : OneZero k A B := fun i =>
  -face k (M:=A.term i) (N:=B.term (target i (-1))) (h i)

def exZero0 (f : Zero0 k A B) : OnePlus k A B := fun i =>
  face k (M:=A.term i) (N:=B.term i) (f i)

def inOneZero (f : OneZero k A B) : OnePlus k A B := fun i =>
  (postD k B i).comp (f i) +
    (preCast k B i).comp ((f (i+1)).comp (sourceOneD k A i))

private theorem zeroIn_read (h : Minus0 k A B) (i : ℤ) (x : Term0 k A i) :
    dMinus0 k (A:=A) (B:=B) h i x =
      postD k B i (h i x) + preCast k B i (h (i+1) (termD k A i x)) := rfl

private theorem face_on_letter {M N : Coh R} (f : Row k M N 0)
    (r : R) (x : stage k M 0) :
    face k f (letter k r ⊗ₜ[k] x) = f (action k M r x) - action k N r (f x) := rfl

private theorem termD_action (A : BoundedCoh R) (i : ℤ) (r : R) (x : Term0 k A i) :
    termD k A i (action k (A.term i) r x) =
      action k (A.term (i+1)) r (termD k A i x) :=
  (A.cochain.d i).map_smul r x

private theorem postD_action (B : BoundedCoh R) (i : ℤ) (r : R)
    (x : Term0 k B (target i (-1))) :
    postD k B i (action k (B.term (target i (-1))) r x) =
      action k (B.term i) r (postD k B i x) :=
  ((castComponent B (postIndex i)).comp
    (B.cochain.d (target i (-1)))).map_smul r x

private theorem preCast_action (B : BoundedCoh R) (i : ℤ) (r : R)
    (x : Term0 k B (target (i+1) (-1))) :
    preCast k B i (action k (B.term (target (i+1) (-1))) r x) =
      action k (B.term i) r (preCast k B i x) :=
  (castComponent B (preIndex i)).map_smul r x

theorem arity_one_mixed_cancellation (h : Minus0 k A B) (i : ℤ) :
    exZero0 k (A:=A) (B:=B) (dMinus0 k (A:=A) (B:=B) h) i +
      inOneZero k (A:=A) (B:=B) (exMinus0 k (A:=A) (B:=B) h) i = 0 := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=Term0 k A i) ?_
  intro a x
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
  change (exZero0 k (A:=A) (B:=B) (dMinus0 k (A:=A) (B:=B) h) i +
      inOneZero k (A:=A) (B:=B) (exMinus0 k (A:=A) (B:=B) h) i)
        (letter k r ⊗ₜ[k] x) = 0
  simp only [exZero0, inOneZero, exMinus0, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, sourceOneD_pure, face_on_letter, zeroIn_read, termD_action,
    map_add, map_neg, map_sub, ← postD_action, ← preCast_action] <;> abel

#print axioms sourceOneD_pure
#print axioms arity_one_mixed_cancellation
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedArityOneMixed
end
