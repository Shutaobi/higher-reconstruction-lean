import HigherReconstruction.D5GeoCubeFractions

/-! A balanced tensor lift along an isomorphism fixing t³.
No base-linearity of φ over K[[t]] is required or inferred. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
open ResidueDual ResidueDual.Parameter
open scoped TensorProduct
universe u
variable {K R S : Type u} [Field K] [Ring R] [Ring S] [Algebra (O K) R] [Algebra (O K) S]

namespace Cube
open PowerSeries

variable [Algebra K R] [Algebra K S]
  {φ : R ≃ₐ[K] S}

def Fixes (φ : R ≃ₐ[K] S) : Prop :=
  φ ((parameter K R)^3) = (parameter K S)^3

theorem Fixes.inverse (h : Fixes φ) : Fixes φ.symm :=
  (AlgEquiv.symm_apply_eq φ).mpr h.symm

theorem Fixes.scale (h : Fixes φ) (m : ℕ) (a : R) :
    φ ((X:O K)^(3*m) • a) = (X:O K)^(3*m) • φ a := by
  unfold Fixes parameter at h
  rw [Algebra.smul_def,Algebra.smul_def,map_pow,map_pow,pow_mul,pow_mul,map_mul,
    map_pow φ,h]

def raw (φ : R ≃ₐ[K] S) (l : L K) : R →+ Localized K S where
  toFun a := part (K:=K) (denominators l).choose
    (φ ((denominators l).choose_spec.choose • a))
  map_zero' := by rw [smul_zero,map_zero,map_zero]
  map_add' := by intros; rw [smul_add,map_add,map_add]

theorem cross (h : Fixes φ) (n m : ℕ) (x y : O K) (a : R)
    (e : frac x (3*n) = frac y (3*m)) :
    part (K:=K) n (φ (x • a)) = part (K:=K) m (φ (y • a)) := by
  have g := (frac_eq_iff x y _ _).mp e
  rw [← part_shift n m,← part_shift m n,← h.scale,← h.scale,smul_smul,smul_smul,
    mul_comm _ x,mul_comm _ y,g,Nat.add_comm n m]

theorem raw_apply (h : Fixes φ) (n : ℕ) (x : O K) (a : R) :
    raw φ (frac x (3*n)) a = part (K:=K) n (φ (x • a)) :=
  cross h _ n _ x a (denominators (frac x (3*n))).choose_spec.choose_spec

def pairing (h : Fixes φ) : L K →+ R →+ Localized K S where
  toFun := raw φ
  map_zero' := by
    ext a
    have hz : frac (0:O K) (3*0) = 0 := by rw [Nat.mul_zero,frac_of_series,map_zero]
    change raw φ 0 a = 0
    rw [← hz,raw_apply h,zero_smul,map_zero,map_zero]
  map_add' := by
    intro l l'
    obtain ⟨n,x,rfl⟩ := denominators l
    obtain ⟨m,y,rfl⟩ := denominators l'
    ext a
    change raw φ _ a = raw φ _ a + raw φ _ a
    rw [frac_add,← Nat.mul_add,raw_apply h,raw_apply h,raw_apply h,add_smul,map_add,
      part_sum,mul_comm x,mul_comm y,mul_smul,mul_smul,h.scale,h.scale]

theorem balanced (h : Fixes φ) (r : O K) (l : L K) (a : R) :
    pairing h (r • l) a = pairing h l (r • a) := by
  obtain ⟨n,x,rfl⟩ := denominators l
  change raw φ _ a = raw φ _ _
  rw [frac_mul_series,raw_apply h,raw_apply h,mul_comm r,mul_smul]

def push (h : Fixes φ) : Localized K R →+ Localized K S :=
  TensorProduct.liftAddHom (pairing h) (balanced h)

theorem push_part (h : Fixes φ) (n : ℕ) (a : R) :
    push h (part (K:=K) n a) = part (K:=K) n (φ a) := by
  change raw φ (frac 1 (3*n)) a = _
  rw [raw_apply h,one_smul]

theorem push_lattice (h : Fixes φ) (a : R) :
    push h (lattice (k:=K) a) = lattice (k:=K) (φ a) := by
  rw [← part_lattice,← part_lattice,push_part]

theorem push_inverse (h : Fixes φ) (z : Localized K R) :
    push h.inverse (push h z) = z := by
  obtain ⟨n,a,rfl⟩ := part_rep z
  rw [push_part,push_part,AlgEquiv.symm_apply_apply]

theorem push_mul (h : Fixes φ) (z z' : Localized K R) :
    push h (z*z') = push h z * push h z' := by
  obtain ⟨n,a,rfl⟩ := part_rep z
  obtain ⟨m,b,rfl⟩ := part_rep z'
  rw [part_mul,push_part,push_part,push_part,part_mul,map_mul]

end Cube

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
