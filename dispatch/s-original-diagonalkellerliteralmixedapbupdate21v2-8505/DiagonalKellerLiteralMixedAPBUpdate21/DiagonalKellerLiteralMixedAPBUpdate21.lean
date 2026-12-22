import HigherReconstruction.DiagonalWalkCoeffs
import HigherReconstruction.DiagonalGraphTable
import Mathlib.Logic.Function.Basic

/-! The smallest original roster exhibiting both sides of a mixed
graph letter: A, P_F, B, in composition order. Slot updates are
read back in the native Walk, retaining the original endpoints and
three individual integer degrees. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (a₀ a₁ : S) (b₀ b₁ : T) (p q d : ℤ)

abbrev literalMixedAPBSlot21 : Fin 3 → Type v :=
  Fin.cases ((L.hom a₀ a₁).X p)
    (Fin.cases ((M.hom b₁ (F.obj a₀)).X q) (fun _ : Fin 1 => (M.hom b₀ b₁).X d))

local notation "E" => literalMixedAPBSlot21 F a₀ a₁ b₀ b₁ p q d

def literalMixedAPBPack21 (xs : ∀ i, E i) :
    Walk (glue F) (Sum.inr b₀) (Sum.inl a₁) :=
  Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p) (xs 0)
    (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₁) (z:=Sum.inl a₀) (p:=q) (xs 1)
      (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=d)
        (xs 2) (.nil (Sum.inr b₀))))

local notation "packed" => literalMixedAPBPack21 F a₀ a₁ b₀ b₁ p q d

theorem literalMixedAPBPack_degree21 (xs : ∀ i, E i) :
    (packed xs).deg = p-1+(q-1+(d-1)) := by
  simp only [literalMixedAPBPack21,deg_cons,deg_nil,add_zero]

theorem literalMixedAPBPack_updateA21 (xs : ∀ i, E i) (a : E 0) :
    packed (Function.update xs 0 a) =
      (Walk.nil (L:=glue F) (Sum.inl a₁)).append
        (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p) a
          (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₁) (z:=Sum.inl a₀) (p:=q) (xs 1)
            (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=d)
              (xs 2) (.nil (Sum.inr b₀))))) := by
  simp only [literalMixedAPBPack21,Function.update_self,
    Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),append_nil]

theorem literalMixedAPBPack_updateP21 (xs : ∀ i, E i) (z : E 1) :
    packed (Function.update xs 1 z) =
      (Walk.cons (L:=glue F) (x:=Sum.inl a₀) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p)
        (xs 0) (.nil (Sum.inl a₀))).append
        (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₁) (z:=Sum.inl a₀) (p:=q) z
          (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=d)
            (xs 2) (.nil (Sum.inr b₀)))) := by
  simp only [literalMixedAPBPack21,Function.update_self,
    Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide),append_cons,append_nil]

theorem literalMixedAPBPack_updateB21 (xs : ∀ i, E i) (b : E 2) :
    packed (Function.update xs 2 b) =
      (Walk.cons (L:=glue F) (x:=Sum.inr b₁) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p) (xs 0)
        (Walk.cons (L:=glue F) (x:=Sum.inr b₁) (y:=Sum.inr b₁) (z:=Sum.inl a₀) (p:=q)
          (xs 1) (.nil (Sum.inr b₁)))).append
        (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=d)
          b (.nil (Sum.inr b₀))) := by
  simp only [literalMixedAPBPack21,Function.update_self,
    Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),append_cons,append_nil]

/-- The literal middle update is already covered by the original
prefix/slot/suffix linearity, without any bar basis assumption. -/
theorem literalMixedAPB_updateP_linear21 {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f) (xs : ∀ i, E i)
    (h : p-1+(q-1+(d-1))+r=n) :
    ∃ e : ((glue F).hom (Sum.inr b₁) (Sum.inl a₀)).X q →ₗ[k]
        ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n,
      ∀ z : E 1, f (packed (Function.update xs 1 z)) (n:=n)
        (by rw [literalMixedAPBPack_degree21]; exact h) =
          e (show ((glue F).hom (Sum.inr b₁) (Sum.inl a₀)).X q from z) := by
  let v : Walk (glue F) (Sum.inl a₀) (Sum.inl a₁) :=
    Walk.cons (L:=glue F) (x:=Sum.inl a₀) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p)
      (xs 0) (.nil (Sum.inl a₀))
  let u : Walk (glue F) (Sum.inr b₀) (Sum.inr b₁) :=
    Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=d)
      (xs 2) (.nil (Sum.inr b₀))
  have hv : v.deg+(q-1+u.deg)+r=n := by
    simpa only [v,u,deg_cons,deg_nil,add_zero] using h
  obtain ⟨e,he⟩ := hf (p:=q) (n:=n) v u hv
  refine ⟨e,fun z => ?_⟩
  calc
    _ = f (v.append (Walk.cons (L:=glue F) (y:=Sum.inr b₁) (z:=Sum.inl a₀) (p:=q) z u))
        (n:=n) (by rw [deg_append,deg_cons]; exact hv) :=
      term_congr f (literalMixedAPBPack_updateP21 F a₀ a₁ b₀ b₁ p q d xs z)
    _ = e z := he z

#print axioms literalMixedAPBPack_degree21
#print axioms literalMixedAPBPack_updateA21
#print axioms literalMixedAPBPack_updateP21
#print axioms literalMixedAPBPack_updateB21
#print axioms literalMixedAPB_updateP_linear21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
