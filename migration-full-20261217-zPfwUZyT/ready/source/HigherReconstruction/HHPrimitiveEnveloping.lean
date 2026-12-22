import HigherReconstruction.HHPrimitiveAdic
import HigherReconstruction.HHBarSquare
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# §4: actual bimodules and functoriality of the two-ended complex

Use the *enveloping* algebra R ⊗ₖ Rᵒᵖ, not R or a commutative quotient.
Postcomposition by its linear maps commutes with both convolutions and
source insertion, so the preceding dévissage applies to the concrete bar
differential and all of its coefficient quotient and kernel maps.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.HHBarMap HigherReconstruction.Spine.Coefficients
open scoped TensorProduct

universe u
variable {k R A : Type u} [Field k] [Ring R] [Algebra k R]

abbrev Env (k R : Type u) [Field k] [Ring R] [Algebra k R] := R ⊗[k] Rᵐᵒᵖ

variable {V W : Type u} [AddCommGroup V] [Module k V] [Module (Env k R) V]
    [IsScalarTower k (Env k R) V] [AddCommGroup W] [Module k W] [Module (Env k R) W]
    [IsScalarTower k (Env k R) W]

def leftIncl (k R : Type u) [Field k] [Ring R] [Algebra k R] : R →ₐ[k] Env k R :=
  Algebra.TensorProduct.includeLeft

def rightIncl (k R : Type u) [Field k] [Ring R] [Algebra k R] : Rᵐᵒᵖ →ₐ[k] Env k R :=
  Algebra.TensorProduct.includeRight

def actions (k R V : Type u) [Field k] [Ring R] [Algebra k R] [AddCommGroup V]
    [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V] :
    Actions k R V where
  left := ((Algebra.lsmul k k V (A := Env k R)).comp (leftIncl k R)).toLinearMap
  right := ((Algebra.lsmul k k V (A := Env k R)).comp (rightIncl k R)).toLinearMap.comp
    (MulOpposite.opLinearEquiv k).toLinearMap
  oneLeft x := by
    change (leftIncl k R 1) • x = x
    rw [map_one,one_smul]
  oneRight x := by
    change (rightIncl k R (MulOpposite.op 1)) • x = x
    rw [MulOpposite.op_one, map_one, one_smul]
  mulLeft a b x := by
    change (leftIncl k R (a*b)) • x = (leftIncl k R a) • (leftIncl k R b) • x
    rw [map_mul, mul_smul]
  mulRight a b x := by
    change (rightIncl k R (MulOpposite.op (a*b))) • x =
      (rightIncl k R (MulOpposite.op b)) • (rightIncl k R (MulOpposite.op a)) • x
    rw [MulOpposite.op_mul, map_mul, mul_smul]
  commute a b x := by
    change (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((1 : R) ⊗ₜ[k] MulOpposite.op b) • x =
      ((1 : R) ⊗ₜ[k] MulOpposite.op b) • (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • x
    rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]

theorem map_left (f : V →ₗ[Env k R] W) (a : R) (x : V) :
    f ((actions k R V).left a x) = (actions k R W).left a (f x) :=
  map_smul f (leftIncl k R a) x

theorem map_right (f : V →ₗ[Env k R] W) (a : R) (x : V) :
    f ((actions k R V).right a x) = (actions k R W).right a (f x) :=
  map_smul f (rightIncl k R (MulOpposite.op a)) x

theorem delta_natural (M : Model k A R) (f : V →ₗ[Env k R] W)
    (φ : Words k A →ₗ[k] V) :
    (f.restrictScalars k).comp (delta M (actions k R V) φ) =
      delta M (actions k R W) ((f.restrictScalars k).comp φ) := by
  apply ext_word
  intro w
  simp only [delta_eq, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    conv_word, LinearMap.flip_apply, LinearMap.restrictScalars_apply, map_add, map_sub,
    map_list_sum, List.map_map, Function.comp_def, map_left, map_right]

theorem d_natural (M : Model k A R) (p : ℤ) (f : V →ₗ[Env k R] W)
    (φ : cochains k V M.g M.u p) :
    post M.g M.u (p+1) (f.restrictScalars k) (d M (actions k R V) p φ) =
      d M (actions k R W) p (post M.g M.u p (f.restrictScalars k) φ) :=
  Subtype.ext (delta_natural M f φ.val)

/-- The concrete bar complex of the common H⁰ algebra and the literal two
enveloping-algebra actions.  Chain identities are proved, not supplied. -/
def barDifferential (M : Model k A R) : Differential k (Env k R) M.g M.u where
  d X _ _ _ _ p := (d M (actions k R X) p).toAddMonoidHom
  sq X _ _ _ _ := d_sq M (actions k R X)
  naturality := fun p f x => d_natural M p f x

/-- Honest coefficient vanishing in the normalized two-ended complex. -/
theorem bar_primitive {C : Type u} [CommRing C] [Algebra k C]
    [Module C V] [IsScalarTower k C V] [SMulCommClass (Env k R) C V]
    (M : Model k A R) (I : Ideal C) [IsNoetherianRing C] [Module.Finite C V]
    [IsAdicComplete I C] [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
    {J : Type*} {Ext : J → Type*} {p : ℤ}
    (cmp : (barDifferential M).SimpleComparison p Ext)
    (bound : ∀ i, Subsingleton (Ext i))
    (z : cochains k V M.g M.u (p+1)) (hz : d M (actions k R V) (p+1) z = 0) :
    ∃ h : cochains k V M.g M.u p, d M (actions k R V) p h = z :=
  (barDifferential M).adic_primitive I hI cmp bound z hz

#print axioms barDifferential
#print axioms bar_primitive
#print axioms actions
#print axioms delta_natural
#print axioms d_natural
end HigherReconstruction.HHPrimitive

