import HigherReconstruction.PeifferJetMatrix
import HigherReconstruction.MoserJetRegular

/-! # Polynomial matrix coordinates of translations, inversion and quotient homomorphisms -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)
open Moser.AffineZariski


def row (i : ι) : A →ₗ[k] k where
  toFun y := b.repr y i
  map_add' x y := by rw [map_add]; rfl
  map_smul' t y := by rw [map_smul]; rfl

theorem entry (p : Bool) (x : A) (q : A →ₗ[k] k) :
    Expression (code b) (fun g => q (side g p x)) := by
  have h : (fun g => q (side g p x)) =
      fun g : group k A => ∑ i, (∑ l, b.repr x l * code b g (p,i,l)) * q (b i) := by
    funext g
    have r (i : ι) : b.repr (side g p x) i = ∑ l, b.repr x l * code b g (p,i,l) :=
      repr_lin b b (side g p) x i
    simp_rw [← r]
    conv => lhs; rw [← b.sum_repr (side g p x)]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [h]
  exact Expression.sum _ (fun i g => (∑ l, b.repr x l * code b g (p,i,l)) * q (b i))
    (fun i _ => Expression.mul
      (Expression.sum _ (fun l g => b.repr x l * code b g (p,i,l))
        (fun l _ => Expression.mul (Expression.const _) (Expression.coord _)))
      (Expression.const _))

theorem translate_left (a : group k A) (e : Coord ι) :
    Expression (code b) (fun g => code b (a*g) e) := by
  rcases e with ⟨p,i,j⟩
  cases p
  · exact entry b false (b j) ((row b i).comp a.val.toLinearMap)
  · exact entry b true (a.val.symm (b j)) (row b i)

theorem translate_right (a : group k A) (e : Coord ι) :
    Expression (code b) (fun g => code b (g*a) e) := by
  rcases e with ⟨p,i,j⟩
  cases p
  · exact entry b false (a.val (b j)) (row b i)
  · exact entry b true (b j) ((row b i).comp a.val.symm.toLinearMap)

omit [Fintype ι] in
theorem inverse_entry (e : Coord ι) :
    Expression (code b) (fun g => code b g⁻¹ e) := by
  rcases e with ⟨p,i,j⟩
  cases p
  · exact Expression.coord (c:=code b) (true,i,j)
  · exact Expression.coord (c:=code b) (false,i,j)

variable {B : Type w} [CommRing B] [Algebra k B] {η : Type} [Fintype η]
    (c : Module.Basis η k B)

omit [Fintype η] in
theorem quotient_entry (π : A →ₐ[k] B) (s : Function.Surjective π)
    (f : group k A →* group k B) (h : ∀ g x, (f g).val (π x) = π (g.val x)) (e : Coord η) :
    Expression (code b) (fun g => code c (f g) e) := by
  rcases e with ⟨p,i,j⟩
  obtain ⟨x,hx⟩ := s (c j)
  have eq : (fun g => code c (f g) (p,i,j)) =
      fun g => (row c i).comp π.toLinearMap (side g p x) := by
    funext g
    cases p
    · change c.repr ((f g).val (c j)) i = c.repr (π (g.val x)) i
      rw [← hx,h]
    · change c.repr (((f g)⁻¹).val (c j)) i = c.repr (π ((g⁻¹).val x)) i
      rw [← hx,← map_inv,h]
  rw [eq]
  exact entry b p x _

#print axioms translate_left
#print axioms quotient_entry
end Frame
end HigherReconstruction.ContactDescent

