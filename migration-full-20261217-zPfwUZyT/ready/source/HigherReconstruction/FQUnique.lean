import HigherReconstruction.FPCut

/-!
# Uniqueness on all series, not just the dense polynomial subalgebra
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



variable (D : Diagram b S) (f g : Paths R →ₐ[R] S)
    (fe : ∀ i, f (e i) = g (e i)) (fa : ∀ a, f (arrow a) = D.X a)
    (ga : ∀ a, g (arrow a) = D.X a)
include fe fa ga

theorem unique_word {m : ℕ} {x : S} (hx : Halt D m x) (y : Paths R) :
    x * f y = x * g y := by
  induction m generalizing x y with
  | zero => rw [Halt] at hx;rw [hx,zero_mul,zero_mul]
  | succ m ih =>
    rw [decomposition y]
    simp only [map_add,map_sum,map_smul,map_mul,fe,fa,ga,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [←mul_assoc,←mul_assoc]
    exact ih (follow hx a) _

omit fe fa ga in
theorem unique_quot (p q : A I b →ₐ[R] S)
    (ve : ∀ i, p (vtx I b i) = q (vtx I b i))
    (aa : ∀ a, p (arr I b a) = D.X a)
    (bb : ∀ a, q (arr I b a) = D.X a)
    {m : ℕ} (h : Halt D m 1) :
    p = q := by
  apply AlgHom.ext
  intro z
  obtain ⟨y,rfl⟩ := surj I b z
  have e := unique_word D (p.comp (π I b)) (q.comp (π I b)) ve aa bb h y
  rw [one_mul,one_mul] at e
  exact e

#print axioms unique_quot
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

