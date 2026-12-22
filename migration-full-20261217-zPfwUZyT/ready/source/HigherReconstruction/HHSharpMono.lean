import HigherReconstruction.HHSharpLaurent

/-! # Normal monomials in the tensor algebra over a (non-field) DVR.

One cannot split off the first letter as an O-basis for the fraction field.
Instead, move a denominator across the balanced product. This proves that
every positive word reduces to one coefficient followed by copies of 1.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

abbrev letter : K k →ₗ[O k] T k := TensorAlgebra.ι (O k)
abbrev base : O k →ₐ[k] T k := IsScalarTower.toAlgHom k (O k) (T k)
abbrev π : T k →ₐ[O k] O k := TensorAlgebra.lift (O k) 0

theorem π_base (b : O k) : π k (base k b) = b :=
  AlgHom.commutes (π k) b

theorem base_injective : Function.Injective (base k) := Function.LeftInverse.injective (π_base k)

theorem π_letter (x : K k) : π k (letter k x) = 0 := TensorAlgebra.lift_ι_apply _ x

theorem letter_mul (x y : K k) : letter k x * letter k y = letter k (x*y) * letter k 1 := by
  obtain ⟨n,b,hb⟩ := denominator k y
  let s := (t k)^n
  have ns : algebraMap (O k) (K k) s ≠ 0 := by
    rw [show s = (t k)^n from rfl,map_pow]
    exact pow_ne_zero _ (base_t_ne k)
  let z := (algebraMap (O k) (K k) s)⁻¹ * x
  have h : s • z = x := by rw [Algebra.smul_def];exact mul_inv_cancel_left₀ ns x
  have e : s • y = b • (1:K k) := by
    rw [show s • y = _ from hb,Algebra.smul_def,mul_one]
  have u : b • z = x*y := by
    symm
    calc
      _ = (s • z) * y := by rw [h]
      _ = z * (s • y) := by rw [smul_mul_assoc,mul_smul_comm]
      _ = _ := by rw [e,mul_smul_comm,mul_one]
  calc
    _ = letter k (s • z) * letter k y := by rw [h]
    _ = letter k z * letter k (s • y) := by rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
    _ = letter k (b • z) * letter k 1 := by rw [e,map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
    _ = _ := by rw [u]

theorem commute_one (x : K k) : Commute (letter k 1) (letter k x) := by
  change letter k 1 * letter k x = _
  rw [letter_mul,one_mul]

def mono (n : ℕ) : K k →ₗ[O k] T k :=
  (LinearMap.mulRight (O k) (letter k 1 ^ n)).comp (letter k)

theorem mono_apply (n : ℕ) (x : K k) : mono k n x = letter k x * letter k 1 ^ n := rfl

theorem mono_zero (x : K k) : mono k 0 x = letter k x := by rw [mono_apply,pow_zero,mul_one]

theorem π_mono (n : ℕ) (x : K k) : π k (mono k n x) = 0 := by
  rw [mono_apply,map_mul,π_letter,zero_mul]

theorem base_mono (b : O k) (n : ℕ) (x : K k) :
    base k b * mono k n x = mono k n (b • x) := by
  rw [map_smul,Algebra.smul_def]
  rfl

theorem mono_base (b : O k) (n : ℕ) (x : K k) :
    mono k n x * base k b = mono k n (b • x) := by
  rw [← base_mono]
  exact (Algebra.commutes b (mono k n x)).symm

theorem mono_mul (n m : ℕ) (x y : K k) :
    mono k n x * mono k m y = mono k (n+m+1) (x*y) := by
  rw [mono_apply,mono_apply,mono_apply,← mul_assoc,mul_assoc (letter k x),
    ((commute_one k y).pow_left n).eq,← mul_assoc,letter_mul,mul_assoc,mul_assoc,
    ← pow_add,← pow_succ']

private def Generated (x : T k) : Prop :=
  ∀ P : T k → Prop, (∀ b, P (base k b)) → (∀ n a, P (mono k n a)) →
    (∀ a b, P a → P b → P (a+b)) → P x

private theorem generated_mul (x y : T k) (hx : Generated k x) (hy : Generated k y) :
    Generated k (x*y) := by
  intro P b m a
  refine hx (fun u => P (u*y)) ?_ ?_ (fun u v hu hv => by dsimp only;rw [add_mul];exact a _ _ hu hv)
  · intro u
    refine hy (fun v => P (base k u * v)) ?_ ?_
      (fun v w hv hw => by dsimp only;rw [mul_add];exact a _ _ hv hw)
    · intro v; rw [← map_mul];exact b _
    · intro n c;rw [base_mono];exact m _ _
  · intro n c
    refine hy (fun v => P (mono k n c * v)) ?_ ?_
      (fun v w hv hw => by dsimp only;rw [mul_add];exact a _ _ hv hw)
    · intro v;rw [mono_base];exact m _ _
    · intro j u;rw [mono_mul];exact m _ _

theorem induction {P : T k → Prop} (b : ∀ r, P (base k r)) (m : ∀ n x, P (mono k n x))
    (a : ∀ x y, P x → P y → P (x+y)) (x : T k) : P x := by
  have h : Generated k x := by
    induction x using TensorAlgebra.induction with
    | algebraMap r => exact fun _ b _ _ => b r
    | ι y => exact fun _ _ m _ => (mono_zero k y) ▸ m 0 y
    | mul u v hu hv => exact generated_mul k u v hu hv
    | add u v hu hv => exact fun X b m a => a _ _ (hu X b m a) (hv X b m a)
  exact h P b m a

end HigherReconstruction.HHSharp.Laurent
