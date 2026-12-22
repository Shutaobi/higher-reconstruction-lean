import HigherReconstruction.HHBarCharPoly

/-! k[t]-module structure on sections via pointwise evaluation.
The image of actual polynomials is stable and the inclusion is
a linear equivalence onto that submodule. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Polys

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
open PolynomialModule


def evaluate (k : Type*) [Field k] : Polynomial k →+* (k → k) :=
  Pi.ringHom fun t => Polynomial.evalRingHom t

scoped instance (priority := high) polyModule (k M : Type*) [Field k] [AddCommGroup M] [Module k M] :
    Module (Polynomial k) (k → M) := Module.compHom _ (evaluate k)

theorem scalar (p : Polynomial k) (x : k → M) (t : k) : (p • x) t = p.eval t • x t := rfl

def realize (k M : Type*) [Field k] [AddCommGroup M] [Module k M] :
    PolynomialModule k M →ₗ[Polynomial k] (k → M) where
  toFun := sections k M
  map_add' := map_add _
  map_smul' p x := funext fun t => eval_smul p x t

theorem Poly.smul {x : k → M} (h : Poly x) (p : Polynomial k) : Poly (p • x) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨p • q,_root_.map_smul (realize k M) p q⟩

def sub (A : Submodule k M) : Submodule (Polynomial k) (k → M) where
  carrier := {z | Poly z ∧ ∀ t, z t ∈ A}
  zero_mem' := ⟨Poly.zero,fun _ => A.zero_mem⟩
  add_mem' := by
    rintro x y ⟨p,h⟩ ⟨q,g⟩
    exact ⟨p.add q,fun t => A.add_mem (h t) (g t)⟩
  smul_mem' := by
    rintro p x ⟨q,h⟩
    exact ⟨q.smul p,fun t => A.smul_mem (p.eval t) (h t)⟩

def sectionMap (A : Submodule k M) : PolynomialModule k A →ₗ[Polynomial k] sub A where
  toFun p := ⟨fun t => (eval t p).val,
    ⟨PolynomialModule.map k A.subtype p,funext fun t => eval_map k A.subtype p t⟩,
    fun t => (eval t p).property⟩
  map_add' x y := Subtype.ext (funext fun t => congrArg Subtype.val (map_add (eval t) x y))
  map_smul' p x := Subtype.ext (funext fun t => congrArg Subtype.val (eval_smul p x t))

theorem sectionMap_bij [Infinite k] (A : Submodule k M) :
    Function.Bijective (sectionMap A) := by
  constructor
  · intro p q e
    apply faithful
    funext t
    exact Subtype.ext (congrFun (congrArg Subtype.val e) t)
  · rintro ⟨z,⟨p,rfl⟩,g⟩
    have h : ∀ i, p i ∈ A := coefficients A p g
    let q : PolynomialModule k A := Finsupp.ofSupportFinite
      (fun i => (⟨p i,h i⟩ : A)) (by
        refine ((p : ℕ →₀ M).support.finite_toSet).subset ?_
        intro i hi
        exact Finsupp.mem_support_iff.mpr fun e => hi (Subtype.ext e))
    have e : PolynomialModule.map k A.subtype q = p := by
      apply Finsupp.ext
      intro i
      rfl
    refine ⟨q,Subtype.ext ?_⟩
    funext t
    exact (eval_map k A.subtype q t).symm.trans (congrArg (eval t) e)

def polynomial [Infinite k] (A : Submodule k M) : PolynomialModule k A ≃ₗ[Polynomial k] sub A :=
  LinearEquiv.ofBijective _ (sectionMap_bij A)

#print axioms polynomial
end HigherReconstruction.Characteristic.K.Polys
