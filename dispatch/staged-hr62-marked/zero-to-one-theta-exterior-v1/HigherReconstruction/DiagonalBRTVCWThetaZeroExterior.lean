import HigherReconstruction.DiagonalBRTVCWOnePrecomposeTheta

/-! The actual Theta precomposition square for the zero-to-one
normalized exterior coface, in total degree zero. The input row may be
arbitrary k-linear; only the actual source chain map is R-linear.
No higher-arity Yoneda operation or homotopy-category claim is used. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedZeroThetaExterior
open scoped TensorProduct
open DiagonalTower (Chain)
open BoundedArityZeroInternal (Term0 Zero0)
open BoundedArityOneMixed (exZero0)
open BoundedOneThetaPrecompose (thetaSourceOne thetaSourceOne_pure)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

/-- Formula (7.1) at arities zero and zero, with the literal source
component and the sign +1. -/
def precomposeZeroTheta (g : Zero0 k B C) (f : Chain A.cochain B.cochain) :
    Zero0 k A C :=
  fun i => (g i).comp (atZero k (M:=A.term i) (N:=B.term i) (f.app i))

private theorem face_on_letter {M N : Coh R} (g : Row k M N 0)
    (r : R) (x : stage k M 0) :
    face k g (letter k r ⊗ₜ[k] x) = g (action k M r x) - action k N r (g x) := rfl

theorem exterior_precomposeZeroTheta (g : Zero0 k B C)
    (f : Chain A.cochain B.cochain) (i : ℤ) :
    exZero0 k (A:=A) (B:=C) (precomposeZeroTheta k (A:=A) (B:=B) (C:=C) g f) i =
      (exZero0 k (A:=B) (B:=C) g i).comp (thetaSourceOne k (A:=A) (B:=B) f i) := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=Term0 k A i) ?_
  intro a x
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
  change exZero0 k (A:=A) (B:=C) (precomposeZeroTheta k (A:=A) (B:=B) (C:=C) g f) i
      (letter k r ⊗ₜ[k] x) =
    ((exZero0 k (A:=B) (B:=C) g i).comp (thetaSourceOne k (A:=A) (B:=B) f i))
      (letter k r ⊗ₜ[k] x)
  simp only [exZero0, LinearMap.comp_apply, thetaSourceOne_pure, face_on_letter, precomposeZeroTheta]
  change g i (f.app i (action k (A.term i) r x)) -
      action k (C.term i) r (g i (f.app i x)) =
    g i (action k (B.term i) r (f.app i x)) -
      action k (C.term i) r (g i (f.app i x))
  have h : f.app i (action k (A.term i) r x) = action k (B.term i) r (f.app i x) :=
    (f.app i).map_smul r x
  rw [h]

#print axioms exterior_precomposeZeroTheta
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedZeroThetaExterior
end
