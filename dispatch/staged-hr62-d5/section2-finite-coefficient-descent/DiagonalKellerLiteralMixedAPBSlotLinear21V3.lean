import HigherReconstruction.DiagonalKellerLiteralMixedAPBSlotStructure21
import Mathlib.Tactic.FinCases

/-! In the original three-slot A–P_F–B roster, both outer updates
are accounted for by the existing Walk Slot condition as well.
The middle update is imported unchanged from the literal pack. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (a₀ a₁ : S) (b₀ b₁ : T) (p q d : ℤ)

local notation "E" => literalMixedAPBSlot21 F a₀ a₁ b₀ b₁ p q d
local notation "packed" => literalMixedAPBPack21 F a₀ a₁ b₀ b₁ p q d

attribute [local instance] literalMixedAPBSlotAdd21 literalMixedAPBSlotModule21

theorem literalMixedAPB_updateA_linear21 {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Table.Walk.Multilinear f) (xs : ∀ i, E i)
    (h : p-1+(q-1+(d-1))+r=n) :
    ∃ e : E 0 →ₗ[k] ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n, ∀ a : E 0,
      f (packed (Function.update xs 0 a)) (n:=n)
        (by rw [literalMixedAPBPack_degree21]; exact h) = e a := by
  let v : Walk (glue F) (Sum.inl a₁) (Sum.inl a₁) := .nil (Sum.inl a₁)
  let u : Walk (glue F) (Sum.inr b₀) (Sum.inl a₀) :=
    Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₁) (z:=Sum.inl a₀) (p:=q)
      (xs 1) (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=d)
        (xs 2) (.nil (Sum.inr b₀)))
  have hv : v.deg+(p-1+u.deg)+r=n := by
    simpa only [v,u,deg_cons,deg_nil,zero_add,add_zero] using h
  obtain ⟨e,he⟩ := hf (p:=p) (n:=n) v u hv
  refine ⟨e,fun a => ?_⟩
  calc
    _ = f (v.append (Walk.cons (L:=glue F) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p) a u))
        (n:=n) (by rw [deg_append,deg_cons]; exact hv) :=
      term_congr f (literalMixedAPBPack_updateA21 F a₀ a₁ b₀ b₁ p q d xs a)
    _ = e a := he a

theorem literalMixedAPB_updateB_linear21 {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Table.Walk.Multilinear f) (xs : ∀ i, E i)
    (h : p-1+(q-1+(d-1))+r=n) :
    ∃ e : E 2 →ₗ[k] ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n, ∀ b : E 2,
      f (packed (Function.update xs 2 b)) (n:=n)
        (by rw [literalMixedAPBPack_degree21]; exact h) = e b := by
  let v : Walk (glue F) (Sum.inr b₁) (Sum.inl a₁) :=
    Walk.cons (L:=glue F) (x:=Sum.inr b₁) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p)
      (xs 0) (Walk.cons (L:=glue F) (x:=Sum.inr b₁) (y:=Sum.inr b₁) (z:=Sum.inl a₀) (p:=q)
        (xs 1) (.nil (Sum.inr b₁)))
  let u : Walk (glue F) (Sum.inr b₀) (Sum.inr b₀) := .nil (Sum.inr b₀)
  have hv : v.deg+(d-1+u.deg)+r=n := by
    simpa only [v,u,deg_cons,deg_nil,add_zero,add_assoc] using h
  obtain ⟨e,he⟩ := hf (p:=d) (n:=n) v u hv
  refine ⟨e,fun b => ?_⟩
  calc
    _ = f (v.append (Walk.cons (L:=glue F) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=d) b u))
        (n:=n) (by rw [deg_append,deg_cons]; exact hv) :=
      term_congr f (literalMixedAPBPack_updateB21 F a₀ a₁ b₀ b₁ p q d xs b)
    _ = e b := he b

theorem literalMixedAPB_update_linear21 {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Table.Walk.Multilinear f) (xs : ∀ i, E i)
    (h : p-1+(q-1+(d-1))+r=n) (i : Fin 3) :
    ∃ e : E i →ₗ[k] ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n, ∀ z : E i,
      f (packed (Function.update xs i z)) (n:=n)
        (by rw [literalMixedAPBPack_degree21]; exact h) = e z := by
  fin_cases i
  · exact literalMixedAPB_updateA_linear21 F a₀ a₁ b₀ b₁ p q d f hf xs h
  · exact literalMixedAPB_updateP_linear21 F a₀ a₁ b₀ b₁ p q d f hf xs h
  · exact literalMixedAPB_updateB_linear21 F a₀ a₁ b₀ b₁ p q d f hf xs h

#print axioms literalMixedAPB_updateA_linear21
#print axioms literalMixedAPB_updateB_linear21
#print axioms literalMixedAPB_update_linear21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
