import HigherReconstruction.PeifferBarRing

/-!
# Quotient by the associator submodule

A potentially nonassociative bilinear product with unit which is
associative modulo an invariant submodule induces an honest k-algebra.
The quotient is taken only in k-modules before constructing the ring.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Butterfly
universe u
variable {k T : Type u} [Field k] [AddCommGroup T] [Module k T]

structure ProductModulo (k T : Type u) [Field k] [AddCommGroup T] [Module k T] where
  μ : T →ₗ[k] T →ₗ[k] T
  η : T
  G : Submodule k T
  lunit : ∀ x, μ η x = x
  runit : ∀ x, μ x η = x
  left : ∀ x y, y ∈ G → μ x y ∈ G
  right : ∀ x y, x ∈ G → μ x y ∈ G
  assoc : ∀ x y z, μ x (μ y z) - μ (μ x y) z ∈ G

namespace ProductModulo
variable (S : ProductModulo k T)

def Body := T ⧸ S.G
instance : AddCommGroup S.Body := inferInstanceAs (AddCommGroup (T ⧸ S.G))
instance : Module k S.Body := inferInstanceAs (Module k (T ⧸ S.G))

def π : T →ₗ[k] S.Body := S.G.mkQ

theorem onto : Function.Surjective S.π := S.G.mkQ_surjective

theorem dies (x : T) : S.π x = 0 ↔ x ∈ S.G := Submodule.Quotient.mk_eq_zero S.G

def onRight (x : T) : S.Body →ₗ[k] S.Body :=
  S.G.liftQ (S.π.comp (S.μ x)) (fun y hy => (S.dies _).2 (S.left x y hy))

theorem onRight_π (x y : T) : S.onRight x (S.π y) = S.π (S.μ x y) := rfl

def descend : T →ₗ[k] S.Body →ₗ[k] S.Body where
  toFun := S.onRight
  map_add' x y := by
    apply LinearMap.ext
    intro u
    obtain ⟨z,rfl⟩ := S.onto u
    simp only [LinearMap.add_apply,onRight_π,map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro u
    obtain ⟨z,rfl⟩ := S.onto u
    simp only [RingHom.id_apply,LinearMap.smul_apply,onRight_π,map_smul]

def bilinear : S.Body →ₗ[k] S.Body →ₗ[k] S.Body :=
  S.G.liftQ S.descend (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    obtain ⟨y,rfl⟩ := S.onto u
    exact (S.dies _).2 (S.right x y hx))

instance : Mul S.Body := ⟨fun x y => S.bilinear x y⟩
instance : One S.Body := ⟨S.π S.η⟩

theorem mul_π (x y : T) : S.π x * S.π y = S.π (S.μ x y) := rfl
theorem one_π : (1 : S.Body) = S.π S.η := rfl

instance : Ring S.Body where
  zero_mul x := by change S.bilinear 0 x = 0; rw [map_zero,LinearMap.zero_apply]
  mul_zero x := map_zero (S.bilinear x)
  left_distrib x y z := map_add (S.bilinear x) y z
  right_distrib x y z := by
    change S.bilinear (x+y) z = _
    rw [map_add,LinearMap.add_apply]
    rfl
  one_mul x := by
    obtain ⟨u,rfl⟩ := S.onto x
    rw [one_π,mul_π,S.lunit]
  mul_one x := by
    obtain ⟨u,rfl⟩ := S.onto x
    rw [one_π,mul_π,S.runit]
  mul_assoc x y z := by
    obtain ⟨u,rfl⟩ := S.onto x
    obtain ⟨v,rfl⟩ := S.onto y
    obtain ⟨w,rfl⟩ := S.onto z
    simp only [mul_π]
    have h := (S.dies _).2 (S.assoc u v w)
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).symm

instance : Algebra k S.Body := Algebra.ofModule
  (fun c x y => by
    change S.bilinear (c • x) y = c • S.bilinear x y
    rw [map_smul,LinearMap.smul_apply])
  (fun c x y => map_smul (S.bilinear x) c y)

variable {R : Type u} [Ring R] [Algebra k R]
  (F : T →ₗ[k] R) (kill : S.G ≤ LinearMap.ker F)
  (one : F S.η = 1) (mul : ∀ x y, F (S.μ x y) = F x * F y)

def lift : S.Body →ₐ[k] R where
  toFun := S.G.liftQ F kill
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := one
  map_mul' x y := by
    obtain ⟨u,rfl⟩ := S.onto x
    obtain ⟨v,rfl⟩ := S.onto y
    exact mul u v
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul]
    change c • F S.η = _
    rw [one]

theorem lift_π (x : T) : S.lift F kill one mul (S.π x) = F x := rfl

#print axioms bilinear
#print axioms lift
end ProductModulo
end HigherReconstruction.PeifferBar.Butterfly

