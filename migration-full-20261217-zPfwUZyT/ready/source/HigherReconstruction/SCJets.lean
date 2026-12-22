import HigherReconstruction.SCProjection

/-!
# Cotangent surjectivity for the formal line and the inverse function test
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Substitution KY

variable [Fintype J]

theorem line_two {a : Line k} (h : Van 1 a) (he : c k [()] a = 0) : Van 2 a := by
  intro u hu
  rcases u with _|⟨i,_|⟨j,w⟩⟩
  · exact h [] (by decide)
  · cases i;exact he
  · simp only [List.length_cons] at hu;omega

theorem c_z (k : Type) [Field k] : c k [()] (z k) = 1 := by
  rw [z,c_letter,if_pos rfl]

theorem onto_first (ρ : Free k J →ₐ[k] Line k) (hs : Function.Surjective ρ) :
    ∃ a, c k [()] (ρ (letter k a)) ≠ 0 := by
  by_contra hn
  have hu (a : J) : Van 2 (ρ (letter k a)) :=
    line_two (positive ρ a) (Classical.byContradiction fun h => hn ⟨a,h⟩)
  obtain ⟨f,hf⟩ := hs (z k)
  have h : Van 1 f := by
    rw [Van.one,←same_origin ρ,hf]
    exact Van.one.mp (letter_order k ())
  have h₂ : Van 2 (ρ f) := by
    rw [decompose h,map_sum]
    simp only [map_mul]
    exact van_sum (fun i => (hu i).mul_r _)
  rw [hf] at h₂
  exact one_ne_zero ((c_z k).symm.trans (h₂ [()] (by decide)))

theorem tangent (g : Free k J →ₐ[k] Free k J)
    (h : ∀ a : J, Van 2 (letter k a - g (letter k a))) : Function.Bijective g := by
  apply tangent_bijective
  intro u
  rw [expand u,map_add,map_smul,map_one,add_sub_add_left_eq_sub,map_sum,
    ←Finset.sum_sub_distrib]
  apply van_sum
  intro a
  have hb : Van 1 (tail a u - g (tail a u)) := by
    rw [Van.one,map_sub,same_origin,sub_self]
  have hh := (h a).mul_r (tail a u)
  have hg := (positive g a).prod hb
  rw [sub_mul] at hh
  rw [mul_sub] at hg
  rw [map_mul,←sub_add_sub_cancel (letter k a * tail a u) (g (letter k a) * tail a u)]
  exact hh.add hg

#print axioms onto_first
#print axioms tangent
end HigherReconstruction.PCDual.GZ.Jacobi.Single
