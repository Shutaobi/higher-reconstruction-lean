import HigherReconstruction.HHPrimitiveFullExt
import Mathlib.RingTheory.Jacobson.Radical

/-!
# §4: the literal bimodule top and its Hom test functor

Do not replace the top by a formal list of dimensions.  Quotient by the
two-sided span of the left and right actions of J(R).  The two radicals
are used on the same original ring: the right annihilation statement
is deduced by finite vector-space duality, not a symmetry assumption.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
open MulOpposite
open scoped TensorProduct
universe u
variable {k R X Y V : Type u} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup X] [Module (Env k R) X]
  [AddCommGroup Y] [Module (Env k R) Y]
  [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]


def radGenerators (k R X : Type u) [Field k] [Ring R] [Algebra k R] [AddCommGroup X]
    [Module (Env k R) X] : Set X :=
  {y | ∃ a ∈ Ring.jacobson R, ∃ x : X, y = leftIncl k R a • x ∨
    y = rightIncl k R (op a) • x}

def bimRad (k R X : Type u) [Field k] [Ring R] [Algebra k R] [AddCommGroup X]
    [Module (Env k R) X] : Submodule (Env k R) X :=
  Submodule.span (Env k R) (radGenerators k R X)

abbrev Head (k R X : Type u) [Field k] [Ring R] [Algebra k R] [AddCommGroup X]
    [Module (Env k R) X] := X ⧸ bimRad k R X

namespace Head

theorem preserve (f : X →ₗ[Env k R] Y) :
    bimRad k R X ≤ (bimRad k R Y).comap f := by
  apply Submodule.span_le.mpr
  rintro y ⟨a,ha,x,rfl|rfl⟩
  · exact Submodule.subset_span (s := radGenerators k R Y) ⟨a,ha,f x,.inl (map_smul f _ _)⟩
  · exact Submodule.subset_span (s := radGenerators k R Y) ⟨a,ha,f x,.inr (map_smul f _ _)⟩

def induced (f : X →ₗ[Env k R] Y) : Head k R X →ₗ[Env k R] Head k R Y :=
  (bimRad k R X).mapQ (bimRad k R Y) f (preserve f)

theorem induced_mk (f : X →ₗ[Env k R] Y) (x : X) :
    induced f ((bimRad k R X).mkQ x) = (bimRad k R Y).mkQ (f x) := rfl

def congr (f : X ≃ₗ[Env k R] Y) : Head k R X ≃ₗ[Env k R] Head k R Y where
  toLinearMap := induced f.toLinearMap
  invFun := induced f.symm.toLinearMap
  left_inv x := by
    obtain ⟨x,rfl⟩ := (bimRad k R X).mkQ_surjective x
    exact congrArg (bimRad k R X).mkQ (f.symm_apply_apply x)
  right_inv y := by
    obtain ⟨y,rfl⟩ := (bimRad k R Y).mkQ_surjective y
    exact congrArg (bimRad k R Y).mkQ (f.apply_symm_apply y)

theorem kills_simple {S : Type u} [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    {a : R} (ha : a ∈ Ring.jacobson R) (s : S) : a • s = 0 := by
  have h : a • s ∈ Module.jacobson R S :=
    Module.le_comap_jacobson (LinearMap.toSpanSingleton R S s) ha
  have z : Module.jacobson R S ≤ (⊥ : Submodule R S) := sInf_le isCoatom_bot
  exact z h

theorem kills_right (S : SimpleRight k R) {a : R} (ha : a ∈ Ring.jacobson R) (s : S.carrier) :
    op a • s = 0 := by
  letI := Opposite.dualLeft (rightAct k R S.carrier)
  letI := Opposite.simple_dual k R S.carrier
  apply Opposite.dual_separates (k:=k)
  intro ξ
  rw [map_zero]
  exact LinearMap.congr_fun (kills_simple ha ξ) s

theorem factors (a : AsHom k R V) (f : X →ₗ[Env k R] V) : bimRad k R X ≤ LinearMap.ker f := by
  apply Submodule.span_le.mpr
  rintro y ⟨r,hr,x,rfl|rfl⟩
  · rw [SetLike.mem_coe,LinearMap.mem_ker,map_smul]
    apply a.e.injective
    apply LinearMap.ext
    intro s
    change a.e ((actions k R V).left r (f x)) s = a.e 0 s
    rw [a.left,kills_right a.source hr,map_zero,map_zero,LinearMap.zero_apply]
  · rw [SetLike.mem_coe,LinearMap.mem_ker,map_smul]
    apply a.e.injective
    apply LinearMap.ext
    intro s
    change a.e ((actions k R V).right r (f x)) s = a.e 0 s
    rw [a.right,kills_right a.target hr,map_zero,LinearMap.zero_apply]

def pre (p : X →ₗ[Env k R] Y) : (Y →ₗ[Env k R] V) →ₗ[k] (X →ₗ[Env k R] V) where
  toFun f := f.comp p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def quotientHom (X : Type u) [AddCommGroup X] [Module (Env k R) X] (a : AsHom k R V) :
    (Head k R X →ₗ[Env k R] V) ≃ₗ[k] (X →ₗ[Env k R] V) :=
  LinearEquiv.ofBijective (pre (bimRad k R X).mkQ) (by
    constructor
    · intro f g h
      exact LinearMap.ext fun y => by
        obtain ⟨x,rfl⟩ := (bimRad k R X).mkQ_surjective y
        exact LinearMap.congr_fun h x
    · intro f
      exact ⟨(bimRad k R X).liftQ f (factors a f),rfl⟩)

def byIso (V : Type u) [AddCommGroup V] [Module k V] [Module (Env k R) V]
    [IsScalarTower k (Env k R) V] (e : X ≃ₗ[Env k R] Y) :
    (Y →ₗ[Env k R] V) ≃ₗ[k] (X →ₗ[Env k R] V) where
  toLinearMap := pre e.toLinearMap
  invFun := pre e.symm.toLinearMap
  left_inv f := LinearMap.ext fun y => congrArg f (e.apply_symm_apply y)
  right_inv f := LinearMap.ext fun x => congrArg f (e.symm_apply_apply x)

def homIso (e : Head k R X ≃ₗ[Env k R] Head k R Y) (a : AsHom k R V) :
    (Y →ₗ[Env k R] V) ≃ₗ[k] (X →ₗ[Env k R] V) :=
  (quotientHom Y a).symm.trans ((byIso V e).trans (quotientHom X a))

#print axioms congr
#print axioms kills_right
#print axioms factors
#print axioms homIso
end Head
end HigherReconstruction.HHPrimitive

