import HigherReconstruction.PeifferNodeCochain
import HigherReconstruction.PeifferIntrinsic
import HigherReconstruction.PeifferLocalSeries

/-! # ω for k[[s]] and intrinsic vanishing for any isomorphic algebra
The ordinary isomorphism need not preserve either selected parameter.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries FixedPhi
universe u
variable {k M D : Type u} [Field k] [AddCommGroup M] [Module k M]
  [CommRing D] [Module D M] [SMulCommClass D k M]

attribute [local instance] Series.isLocal Series.isNoetherian

def curve (k : Type u) [Field k] : Parameter k (O k) (O k) where
  q := AlgHom.id _ _
  onto := Function.surjective_id
  small := by
    have h : LinearMap.ker (AlgHom.id k (O k)).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr Function.injective_id
    rw [h]
    infer_instance
  g := RingHom.id _
  scalar _ := rfl
  I := PUnit.{u+1}
  basis := Module.Basis.singleton _ _

theorem at_one (f : O k →ₗ[O k] O k) (x : O k) : f x = x * f 1 := by
  exact (congrArg f (mul_one x).symm).trans (map_smul f x 1)

def evalOne : (O k →ₗ[O k] O k) ≃ₗ[k] O k where
  toFun f := f 1
  invFun y := (LinearMap.id : O k →ₗ[O k] O k).smulRight y
  left_inv f := LinearMap.ext fun x => (at_one f x).symm
  right_inv y := one_mul y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical

def read : Omega k (O k) ≃ₗ[k] O k := (Omega.dual (curve k).basis).trans evalOne

theorem read_left (x : O k) (f : Omega k (O k)) :
    read ((curve k).actions.left x f) = x * read f := by
  change Omega.dual (curve k).basis (Omega.left x f) 1 = x * Omega.dual (curve k).basis f 1
  rw [Omega.dual_left,one_mul]
  exact at_one _ x

theorem read_right (x : O k) (f : Omega k (O k)) :
    read ((curve k).actions.right f x) = read f * x := by
  change Omega.dual (curve k).basis (Omega.right x f) 1 = Omega.dual (curve k).basis f 1 * x
  rw [Omega.dual_right,mul_one,mul_comm]
  exact at_one _ x

theorem curve_hh_zero : Subsingleton (curve k).actions.HH3 :=
  vanishing _ read read_left

variable {A R : Type u} [Ring A] [Algebra k A] [Ring R] [Algebra (O k) R]
  [Algebra k R] [IsScalarTower k (O k) R] (F : Parameter k A R)
  (θ : A ≃ₐ[k] O k)

include θ in
theorem any_hh_zero : Subsingleton F.actions.HH3 := by
  letI := curve_hh_zero (k:=k)
  exact (F.intrinsic (curve k) θ).change.transportEquiv.injective.subsingleton

def any_read : Omega k R ≃ₗ[k] O k :=
  (F.intrinsic (curve k) θ).dual.trans read

theorem any_read_left (x : A) (f : Omega k R) :
    any_read F θ (F.actions.left x f) = θ x * any_read F θ f := by
  exact (congrArg read ((F.intrinsic (curve k) θ).change.coeff.left x f)).trans
    (read_left _ _)

theorem any_read_right (x : A) (f : Omega k R) :
    any_read F θ (F.actions.right f x) = any_read F θ f * θ x := by
  exact (congrArg read ((F.intrinsic (curve k) θ).change.coeff.right f x)).trans
    (read_right _ _)

variable {B S : Type u} [Ring B] [Algebra k B] [Ring S] [Algebra (O k) S] [Algebra k S]
  [IsScalarTower k (O k) S] (G : Parameter k B S) (φ : A ≃ₐ[k] B)

include θ in
theorem orbit_curve (x : F.actions.HH3) (y : G.actions.HH3) :
    (F.intrinsic G φ).change.transportEquiv '' FixedPhi.cyclic (Subring.center R) x =
      FixedPhi.cyclic (Subring.center S) y := by
  letI := any_hh_zero G (φ.symm.trans θ)
  ext w
  constructor
  · exact fun _ => ⟨0,Subsingleton.elim _ _⟩
  · exact fun _ => ⟨x,FixedPhi.mem_cyclic x,Subsingleton.elim _ _⟩
#print axioms orbit_curve

#print axioms any_read_left
#print axioms any_read_right
#print axioms read_left
#print axioms read_right
#print axioms any_hh_zero
end HigherReconstruction.ResidueDual.Node

