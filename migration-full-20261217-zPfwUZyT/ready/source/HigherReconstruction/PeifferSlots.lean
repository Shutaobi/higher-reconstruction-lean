import HigherReconstruction.PeifferCofinal

/-! # Explicit Čech fractions in the principal-parts quotient -/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


open PowerSeries
namespace Parameter

variable {S : Type u} [Ring S] [Algebra (O k) S] 
  {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) R)



abbrev parameter (k R : Type u) [Field k] [Ring R] [Algebra (O k) R] : R :=
  algebraMap (O k) R X

def slot (n : ℕ) : R →ₗ[O k] Principal k R :=
  (principal (k:=k)).comp (TensorProduct.mk (O k) (L k) R (frac 1 n))

theorem slot_zero (x : R) : slot (k:=k) 0 x = 0 := by
  change principal (k:=k) (frac 1 0 ⊗ₜ[O k] x) = _
  rw [frac_of_series,map_one]
  exact principal_zero_lattice x

theorem slot_scale (n m : ℕ) (x : R) :
    slot (k:=k) (n+m) ((parameter k R)^m * x) = slot (k:=k) n x := by
  rw [parameter,← map_pow,← Algebra.smul_def]
  change principal (k:=k) (frac 1 (n+m) ⊗ₜ[O k] (X^m • x)) =
    principal (k:=k) (frac 1 n ⊗ₜ[O k] x)
  rw [← TensorProduct.smul_tmul,frac_mul_series,mul_one,← one_mul (X^m : O k),frac_shift]

theorem slot_sum (n m : ℕ) (x y : R) :
    slot (k:=k) n x + slot (k:=k) m y =
      slot (k:=k) (n+m) ((parameter k R)^m*x + (parameter k R)^n*y) := by
  rw [map_add,slot_scale,Nat.add_comm n m,slot_scale]

theorem slot_rep (z : Principal k R) : ∃ n x, slot (k:=k) n x = z := by
  obtain ⟨y,rfl⟩ := principal_surj z
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0,0,by rw [map_zero,map_zero]⟩
  | tmul l x =>
    obtain ⟨n,a,rfl⟩ := frac_repr l
    refine ⟨n,a • x,?_⟩
    change principal (k:=k) (frac 1 n ⊗ₜ[O k] (a • x)) = _
    rw [← TensorProduct.smul_tmul,frac_mul_series,mul_one]
  | add x y hx hy =>
    obtain ⟨n,a,ha⟩ := hx
    obtain ⟨m,c,hc⟩ := hy
    rw [map_add,← ha,← hc,slot_sum]
    exact ⟨_,_,rfl⟩

theorem slot_apply (f : R →ₗ[O k] R) (n : ℕ) (x : R) :
    onPrincipal f (slot (k:=k) n x) = slot (k:=k) n (f x) :=
  onPrincipal_pure f _ _

theorem slot_smul [Algebra k R] [IsScalarTower k (O k) R] (n : ℕ) (r : k) (x : R) :
    slot (k:=k) n (r • x) = r • slot (k:=k) n x :=
  map_smul ((slot n).restrictScalars k) r x

include b in
theorem lattice_injective : Function.Injective (lattice (k:=k) (B:=R)) := by
  classical
  intro x y e
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply map_inj
  rw [← lCoords_lattice,← lCoords_lattice,e]

include b in
theorem slot_kernel (n : ℕ) (x : R) :
    slot (k:=k) n x = 0 ↔ ∃ y, x = (parameter k R)^n * y := by
  constructor
  · intro h
    have mem : frac 1 n ⊗ₜ[O k] x ∈ LinearMap.range (lattice (k:=k) (B:=R)) :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨y,hy⟩ := mem
    refine ⟨y,lattice_injective b ?_⟩
    rw [parameter,← map_pow,← Algebra.smul_def,map_smul,hy,TensorProduct.smul_tmul',
      frac_mul_series,mul_one]
    have eq : frac (X^n : O k) n = 1 := by
      simpa [frac_of_series] using (frac_shift (k:=k) 1 0 n)
    rw [eq]
    rfl
  · rintro ⟨y,rfl⟩
    simpa [slot_zero] using (slot_scale (k:=k) 0 n y)

include b in
omit [Fintype ι] in
theorem cancel_parameter (n : ℕ) {x y : R}
    (h : (parameter k R)^n * x = (parameter k R)^n * y) : x = y := by
  rw [parameter,← map_pow,← Algebra.smul_def,← Algebra.smul_def] at h
  have e := congrArg b.repr h
  rw [map_smul,map_smul] at e
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  exact mul_left_cancel₀ (pow_ne_zero n (PowerSeries.X_ne_zero (R:=k)))
    (congrArg (fun q : ι →₀ O k => q i) e)

#print axioms cancel_parameter
#print axioms slot_rep
#print axioms slot_kernel
end Parameter
end HigherReconstruction.ResidueDual

