import HigherReconstruction.PeifferSlots

/-!
A folded algebra is an honest (not supercommutative) algebra with its
even subalgebra marked and its odd subspace specified. An even change
does not presuppose any agreement of odd–odd products.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u


structure Fold (K R W : Type u) [Field K] [Ring R] [Algebra K R] [Ring W] [Algebra K W] where
  i : R →ₐ[K] W
  inj : Function.Injective i
  B : Submodule K W
  split : ∀ z : W, ∃ a : R, ∃ b ∈ B, z = i a + b
  disjoint : ∀ a : R, i a ∈ B → a = 0
  left : ∀ (a : R) {b : W}, b ∈ B → i a * b ∈ B
  right : ∀ {b : W}, b ∈ B → ∀ a : R, b * i a ∈ B
  pair : ∀ {b c : W}, b ∈ B → c ∈ B → ∃ a, i a = b*c

variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

namespace Fold
variable (X)

def L (a : R) (b : X.B) : X.B := ⟨X.i a * b, X.left a b.property⟩
def D (a : R) (b : X.B) : X.B := ⟨b.val * X.i a, X.right b.property a⟩

def sum : R × X.B →ₗ[K] W :=
  X.i.toLinearMap.comp (LinearMap.fst _ _ _) + X.B.subtype.comp (LinearMap.snd _ _ _)

theorem sum_apply (a : R) (b : X.B) : X.sum (a,b) = X.i a + b := rfl

theorem sum_bijective : Function.Bijective X.sum := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,b⟩ e
    rw [sum_apply] at e
    have ha := X.disjoint a (by rw [eq_neg_of_add_eq_zero_left e]; exact X.B.neg_mem b.property)
    subst a
    rw [map_zero,zero_add] at e
    exact Prod.ext rfl (Subtype.ext e)
  · intro z
    obtain ⟨a,b,h,e⟩ := X.split z
    exact ⟨(a,⟨b,h⟩),e.symm⟩

def chart : (R × X.B) ≃ₗ[K] W := LinearEquiv.ofBijective X.sum X.sum_bijective

theorem chart_sum (a : R) (b : X.B) : X.chart (a,b) = X.i a + b := rfl

end Fold

structure EvenChange (X : Fold K R W) (Y : Fold K S W') (φ : R ≃ₐ[K] S) where
  ψ : W ≃ₗ[K] W'
  marked : ∀ a, ψ (X.i a) = Y.i (φ a)
  odd : ∀ b, ψ b ∈ Y.B ↔ b ∈ X.B
  left : ∀ a b, ψ (X.i a*b) = Y.i (φ a)*ψ b
  right : ∀ b a, ψ (b*X.i a) = ψ b*Y.i (φ a)

namespace EvenChange

def assemble (φ : R ≃ₐ[K] S) (p : X.B ≃ₗ[K] Y.B) : W ≃ₗ[K] W' :=
  X.chart.symm.trans ((φ.toLinearEquiv.prodCongr p).trans Y.chart)

theorem assemble_sum (φ : R ≃ₐ[K] S) (p : X.B ≃ₗ[K] Y.B) (a : R) (b : X.B) :
    assemble φ p (X.i a + b) = Y.i (φ a) + p b := by
  rw [← X.chart_sum]
  simp only [assemble,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

def form (φ : R ≃ₐ[K] S) (p : X.B ≃ₗ[K] Y.B)
    (hl : ∀ a b, p (X.L a b) = Y.L (φ a) (p b))
    (hr : ∀ a b, p (X.D a b) = Y.D (φ a) (p b)) :
    EvenChange X Y φ where
  ψ := assemble φ p
  marked := by
    intro a
    simpa only [map_zero,Submodule.coe_zero,add_zero] using assemble_sum φ p a 0
  odd := by
    intro z
    obtain ⟨a,b,h,rfl⟩ := X.split z
    rw [show assemble φ p (X.i a + b) = _ from assemble_sum φ p a ⟨b,h⟩]
    constructor
    · intro hy
      have he := Y.disjoint (φ a) (by simpa only [add_sub_cancel_right] using Y.B.sub_mem hy (p ⟨b,h⟩).property)
      have hz : a = 0 := φ.injective (he.trans (map_zero φ).symm)
      rwa [hz,map_zero,zero_add]
    · intro hx
      have he := X.disjoint a (by simpa only [add_sub_cancel_right] using X.B.sub_mem hx h)
      rw [he,map_zero,map_zero,zero_add]
      exact (p ⟨b,h⟩).property
  left := by
    intro a z
    obtain ⟨r,b,h,rfl⟩ := X.split z
    have e : X.i a*b = (X.L a ⟨b,h⟩).val := rfl
    rw [mul_add,← map_mul,e,assemble_sum,hl,map_mul,map_mul]
    rw [show assemble φ p (X.i r + b) = _ from assemble_sum φ p r ⟨b,h⟩,mul_add]
    rfl
  right := by
    intro z a
    obtain ⟨r,b,h,rfl⟩ := X.split z
    have e : b*X.i a = (X.D a ⟨b,h⟩).val := rfl
    rw [add_mul,← map_mul,e,assemble_sum,hr,map_mul,map_mul]
    rw [show assemble φ p (X.i r + b) = _ from assemble_sum φ p r ⟨b,h⟩,add_mul]
    rfl

end EvenChange

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
