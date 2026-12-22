import HigherReconstruction.PeifferSlots

/-! # Rewriting /tⁱ into /(t′)ⁿⁱ and compatibility with addition of denominators -/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


open PowerSeries
namespace Parameter

variable {S : Type u} [Ring S] [Algebra (O k) S] 
  [Algebra k R] [IsScalarTower k (O k) R] [Algebra k S] [IsScalarTower k (O k) S]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) R)


variable {φ : R ≃ₐ[k] S}

structure Step (φ : R ≃ₐ[k] S) where
  n : ℕ
  z : S
  eq : (parameter k S)^n = φ (parameter k R) * z

namespace Step
def chosen [IsLocalRing (O k)] (b : Module.Basis ι (O k) R) (φ : R ≃ₐ[k] S) : Step φ :=
  ⟨Classical.choose (cofinal b φ), Classical.choose (Classical.choose_spec (cofinal b φ)),
   Classical.choose_spec (Classical.choose_spec (cofinal b φ))⟩

variable (p : Step φ)
omit [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [Algebra (O k) S] in
theorem central (φ : R ≃ₐ[k] S) (i : ℕ) (x : S) :
    φ (parameter k R)^i * x = x * φ (parameter k R)^i := by
  obtain ⟨y,rfl⟩ := φ.surjective x
  rw [← map_pow,← map_mul,← map_mul,parameter,← map_pow,Algebra.commutes]

include b in
omit [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [Fintype ι] in
theorem z_commutes (x : S) : p.z * x = x * p.z := by
  apply φ.symm.injective
  apply cancel_parameter b 1
  rw [pow_one]
  apply φ.injective
  rw [map_mul φ,map_mul φ,φ.apply_symm_apply,φ.apply_symm_apply,← mul_assoc,
    ← mul_assoc,← p.eq]
  have h := central φ 1 x
  rw [pow_one] at h
  rw [h,mul_assoc,← p.eq,parameter,← map_pow,Algebra.commutes]

omit [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] in
theorem clear (i : ℕ) :
    φ (parameter k R)^i * p.z^i = parameter k S ^ (p.n*i) := by
  have h : Commute (φ (parameter k R)) p.z := by
    simpa only [pow_one] using central φ 1 p.z
  rw [pow_mul,p.eq,h.mul_pow]

def translate (i : ℕ) : R →ₗ[k] Principal k S :=
  ((slot (p.n*i)).restrictScalars k).comp ((LinearMap.mulLeft k (p.z^i)).comp φ.toLinearMap)

omit [IsScalarTower k (O k) R] in
theorem translate_apply (i : ℕ) (x : R) :
    p.translate i x = slot (k:=k) (p.n*i) (p.z^i * φ x) := rfl

omit [IsScalarTower k (O k) R] in
theorem shift (i j : ℕ) (x : R) :
    p.translate (i+j) (parameter k R ^ j * x) = p.translate i x := by
  rw [translate_apply,translate_apply,Nat.mul_add,map_mul φ,map_pow φ,← mul_assoc,
    ← central, Nat.add_comm i j,pow_add,← mul_assoc,p.clear,mul_assoc,slot_scale]

omit [IsScalarTower k (O k) R] in
theorem kill (i : ℕ) (x : R) : p.translate i ((parameter k R)^i * x) = 0 := by
  have h := p.shift 0 i x
  rw [Nat.zero_add] at h
  rw [h,translate_apply,Nat.mul_zero,slot_zero]

include b in
omit [IsScalarTower k (O k) R] in
theorem agree_same (i : ℕ) (x y : R) (h : slot (k:=k) i x = slot (k:=k) i y) :
    p.translate i x = p.translate i y := by
  rw [← sub_eq_zero,← map_sub] at h ⊢
  obtain ⟨z,hz⟩ := (slot_kernel b i _).mp h
  rw [hz,kill]

include b in
omit [IsScalarTower k (O k) R] in
theorem agree (i j : ℕ) (x y : R) (h : slot (k:=k) i x = slot (k:=k) j y) :
    p.translate i x = p.translate j y := by
  rw [← p.shift i j x,← p.shift j i y,Nat.add_comm j i]
  apply p.agree_same b
  rw [slot_scale,Nat.add_comm i j,slot_scale,h]

#print axioms chosen
#print axioms z_commutes
#print axioms agree
end Step
end Parameter
end HigherReconstruction.ResidueDual

