import HigherReconstruction.DiagonalBRTVCWArityOneMixedFace

/-! Precomposition with the actual arity-zero Theta of a native chain
map, on arity-one Yoneda rows and all bounded coherent objects. The
sign in Chen--Wang (7.1) is +1 here because the actual source map has
degree zero. The resulting map intertwines the actual one-letter
internal differential; no claim about positive-arity external parts or
a constructed H^0 functor is made. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedOneThetaPrecompose
open scoped TensorProduct
open DiagonalTower (Chain)
open BoundedArityZeroInternal (Term0 termD)
open BoundedArityOneMixed (OneZero sourceOneD sourceOneD_pure inOneZero)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

/-- The exact factor in formula (7.1): leave the reduced letter fixed
and apply the literal degree-i component of the source chain map. -/
def thetaSourceOne (f : Chain A.cochain B.cochain) (i : ℤ) :
    stage k (A.term i) 1 →ₗ[k] stage k (B.term i) 1 :=
  TensorProduct.map (LinearMap.id : Reduced k R →ₗ[k] Reduced k R)
    (atZero k (M:=A.term i) (N:=B.term i) (f.app i))

theorem thetaSourceOne_pure (f : Chain A.cochain B.cochain) (i : ℤ)
    (a : Reduced k R) (x : Term0 k A i) :
    thetaSourceOne k (A:=A) (B:=B) f i (a ⊗ₜ[k] x) =
      a ⊗ₜ[k] (f.app i x) := by
  simp only [thetaSourceOne, TensorProduct.map_tmul, LinearMap.id_apply] <;> rfl

def precomposeOneTheta (g : OneZero k B C) (f : Chain A.cochain B.cochain) :
    OneZero k A C :=
  fun i => (g i).comp (thetaSourceOne k (A:=A) (B:=B) f i)

theorem precomposeOneTheta_pure (g : OneZero k B C) (f : Chain A.cochain B.cochain)
    (i : ℤ) (a : Reduced k R) (x : Term0 k A i) :
    precomposeOneTheta k (A:=A) (B:=B) (C:=C) g f i (a ⊗ₜ[k] x) =
      g i (a ⊗ₜ[k] (f.app i x)) := by
  rw [precomposeOneTheta, LinearMap.comp_apply, thetaSourceOne_pure]

theorem sourceOneD_theta_comp (f : Chain A.cochain B.cochain) (i : ℤ) :
    (sourceOneD k B i).comp (thetaSourceOne k (A:=A) (B:=B) f i) =
      (thetaSourceOne k (A:=A) (B:=B) f (i+1)).comp (sourceOneD k A i) := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=Term0 k A i) ?_
  intro a x
  simp only [LinearMap.comp_apply, thetaSourceOne_pure, sourceOneD_pure]
  exact congrArg (fun y : Term0 k B (i+1) => a ⊗ₜ[k] y) (f.comm i x)

/-- The actual one-letter internal differential commutes with
precomposition by the arity-zero Theta of the native chain map f. -/
theorem inOneZero_precomposeOneTheta (g : OneZero k B C)
    (f : Chain A.cochain B.cochain) (i : ℤ) :
    inOneZero k (A:=A) (B:=C) (precomposeOneTheta k (A:=A) (B:=B) (C:=C) g f) i =
      (inOneZero k (A:=B) (B:=C) g i).comp (thetaSourceOne k (A:=A) (B:=B) f i) := by
  apply LinearMap.ext
  intro x
  have eq := LinearMap.congr_fun (sourceOneD_theta_comp k (A:=A) (B:=B) f i) x
  simp only [LinearMap.comp_apply] at eq
  simp only [inOneZero, precomposeOneTheta, LinearMap.add_apply, LinearMap.comp_apply, eq]

#print axioms precomposeOneTheta_pure
#print axioms sourceOneD_theta_comp
#print axioms inOneZero_precomposeOneTheta
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedOneThetaPrecompose
end
