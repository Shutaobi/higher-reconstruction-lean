import HigherReconstruction.GRGamma
import HigherReconstruction.GRPaths

/-!
# Coefficient naturality on the Ginzburg arrow tags
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')
theorem lift_tag {X X' Y Y' : Type u} {j : X → Y} {i : X' → Y'} {g : Y' → Y}
    (hr : ∀ x y, j x = g y → ∃ z, i z = y)
    (w : List Y') (u : List X) (h : u.map j = w.map g) :
    ∃ v : List X', v.map i = w := by
  induction w generalizing u with
  | nil => exact ⟨[],rfl⟩
  | cons y w ih =>
    cases u with
    | nil => contradiction
    | cons x u =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      obtain ⟨z,hz⟩ := hr x y h₁
      obtain ⟨v,hv⟩ := ih _ h₂
      exact ⟨z::v,by rw [List.map_cons,hz,hv]⟩

theorem read_naturality {X X' Y Y' : Type u} (j : X → Y) (i : X' → Y')
    (f : X' → X) (g : Y' → Y) (hj : Function.Injective j) (hi : Function.Injective i)
    (comm : ∀ z, g (i z) = j (f z)) (hr : ∀ x y, j x = g y → ∃ z, i z = y)
    (w : List Y') (F : List X → k) (G : List X' → k)
    (eq : ∀ v : List X', F (v.map f) = G v) : read j F (w.map g) = read i G w := by
  by_cases h : ∃ v : List X', v.map i = w
  · obtain ⟨v,rfl⟩ := h
    have hw : (v.map i).map g = (v.map f).map j := by
      rw [List.map_map,List.map_map,show g ∘ i = j ∘ f from funext comm]
    rw [hw,read_map hi,read_map hj,eq]
  · rw [read_out i _ _ h,read_out j]
    rintro ⟨u,hu⟩
    exact h (lift_tag hr w u hu)

namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem original_range (x : J) (y : Letter I' J') (h : original x = L.letter y) :
    ∃ z, original z = y := by
  rcases y with (a|a)|i
  · exact ⟨a,rfl⟩
  · cases h
  · cases h

theorem paired_range (x : J ⊕ J) (y : Letter I' J') (h : double x = L.letter y) :
    ∃ z, double z = y := by
  rcases y with a|i
  · exact ⟨a,rfl⟩
  · cases h

#print axioms read_naturality
#print axioms paired_range
end Relabel
end HigherReconstruction.PCDual.GZ
