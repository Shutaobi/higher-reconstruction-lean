import HigherReconstruction.CompletedDiagonalOperators

/-!
# Exterior algebra maps across a genuine coefficient homomorphism

An f-semilinear map of generators extends to a ring homomorphism of
the actual exterior algebras. Its interaction with contraction is
proved on exterior words, including the coefficient change.
-/

namespace HigherReconstruction.SemilinearExterior

open CompletedDiagonalOperators

noncomputable section

variable {R T V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]

def coeffAlgebra (f : R →+* T) : Algebra R (Ext T W) :=
  ((algebraMap T (Ext T W)).comp f).toAlgebra'
    (fun r x ↦ Algebra.commutes (f r) x)

def axisMap (f : R →+* T) (g : V →ₛₗ[f] W) :
    let _ := coeffAlgebra (W := W) f
    V →ₗ[R] Ext T W := by
  letI := coeffAlgebra (W := W) f
  refine ⟨⟨fun v ↦ ExteriorAlgebra.ι T (g v), ?_⟩, ?_⟩
  · intro x y
    change ExteriorAlgebra.ι T (g (x + y)) = ExteriorAlgebra.ι T (g x) + ExteriorAlgebra.ι T (g y)
    rw [map_add, map_add]
  · intro r x
    change ExteriorAlgebra.ι T (g (r • x)) =
      algebraMap T (Ext T W) (f r) * ExteriorAlgebra.ι T (g x)
    rw [map_smulₛₗ, map_smul, Algebra.smul_def]

def asAlg (f : R →+* T) (g : V →ₛₗ[f] W) :
    let _ := coeffAlgebra (W := W) f
    Ext R V →ₐ[R] Ext T W := by
  letI := coeffAlgebra (W := W) f
  exact ExteriorAlgebra.lift R ⟨axisMap f g, fun v ↦ ExteriorAlgebra.ι_sq_zero (g v)⟩

def map (f : R →+* T) (g : V →ₛₗ[f] W) : Ext R V →+* Ext T W := by
  letI := coeffAlgebra (W := W) f
  exact (asAlg f g).toRingHom

@[simp] theorem map_ι (f : R →+* T) (g : V →ₛₗ[f] W) (v : V) :
    map f g (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι T (g v) := by
  letI := coeffAlgebra (W := W) f
  change (asAlg f g) (ExteriorAlgebra.ι R v) = _
  exact ExteriorAlgebra.lift_ι_apply R (axisMap f g)
    (fun x ↦ ExteriorAlgebra.ι_sq_zero (g x)) v

@[simp] theorem map_coefficient (f : R →+* T) (g : V →ₛₗ[f] W) (r : R) :
    map f g (algebraMap R (Ext R V) r) = algebraMap T (Ext T W) (f r) := by
  letI := coeffAlgebra (W := W) f
  exact (asAlg f g).commutes r

theorem map_scalar (f : R →+* T) (g : V →ₛₗ[f] W) (r : R) (x : Ext R V) :
    map f g (r • x) = f r • map f g x := by
  rw [Algebra.smul_def, map_mul, map_coefficient, ← Algebra.smul_def]

theorem map_contract (f : R →+* T) (g : V →ₛₗ[f] W)
    (a : Module.Dual R V) (b : Module.Dual T W)
    (h : ∀ v, b (g v) = f (a v)) (x : Ext R V) :
    contract b (map f g x) = map f g (contract a x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [map_coefficient, CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change contract b (map f g (ExteriorAlgebra.ι R v * x)) =
      map f g (contract a (ExteriorAlgebra.ι R v * x))
    simp only [map_mul, map_ι, CliffordAlgebra.contractLeft_ι_mul, h, hx, map_sub, map_scalar]

theorem map_left_inv (f : R →+* T) (s : T →+* R)
    (g : V →ₛₗ[f] W) (h : W →ₛₗ[s] V)
    (hr : ∀ r, s (f r) = r) (hv : ∀ v, h (g v) = v) (x : Ext R V) :
    map s h (map f g x) = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [map_coefficient, map_coefficient, hr]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change map s h (map f g (ExteriorAlgebra.ι R v * x)) = ExteriorAlgebra.ι R v * x
    simp only [map_mul, map_ι, hv, hx]

#print axioms map_ι
#print axioms map_coefficient
#print axioms map_contract
#print axioms map_left_inv

end

end HigherReconstruction.SemilinearExterior

