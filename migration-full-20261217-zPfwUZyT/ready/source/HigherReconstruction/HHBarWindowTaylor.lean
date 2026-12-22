import HigherReconstruction.HHBarWindow

/-!
# §4: descent to the strict reindexed A∞ model

The section of a Window is only graded. We use surjectivity of its
projection for the twisting equation. The only omitted terms are killed
by the *target quotient*, not put equal to zero on the full dg side.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {I : Type u} {N : Model k I R} (w : Window E N (c-1))

open HigherReconstruction.BarNormalizedDefect

noncomputable def windowTaylor : Words k I →ₗ[k] P.Trunc c :=
  (P.cutTaylor c t).comp (expand w.j)

theorem windowTaylor_projection :
    (P.windowTaylor t w).comp (expand w.proj.f) = P.cutTaylor c t := by
  rw [windowTaylor,LinearMap.comp_assoc,w.jp,P.cutTaylor_factors]

theorem windowTaylor_grade (z : List I) :
    P.windowTaylor t w (word z) ∈ P.truncW c (degree N.g z + 1) := by
  let V := (P.truncW c (degree N.g z + 1)).comap (P.cutTaylor c t)
  have h := expand_word_grade w.j N.g E.g w.gr z
  change (LinearMap.id : Words k B →ₗ[k] Words k B) (expand w.j (word z)) ∈ V
  apply map_mem_of_single
  intro a ha
  have e : degree E.g (FreeMonoid.toList a) = degree N.g z :=
    (Finsupp.mem_supported k _).mp h ha
  change P.cutTaylor c t (word (FreeMonoid.toList a)) ∈ P.truncW c (degree N.g z + 1)
  rw [← e]
  exact P.cutTaylor_grade _ _ _

theorem windowTaylor_nil : P.windowTaylor t w (word []) = 0 := by
  rw [windowTaylor,LinearMap.comp_apply,expand_empty,← word_nil,cutTaylor_nil]

theorem windowTaylor_unit : P.windowTaylor t w (word [N.u]) = 1 := by
  rw [windowTaylor,LinearMap.comp_apply,expand_singleton,w.st.unit,letter_single,
    one_smul,P.cutTaylor_unit]

theorem windowTaylor_strict (z : List I) (hu : N.u ∈ z) (len : 2 ≤ z.length) :
    P.windowTaylor t w (word z) = 0 := by
  exact linear_kill (P.cutTaylor c t) (P := fun v => E.u ∈ v ∧ 2 ≤ v.length)
    (fun v hv => P.cutTaylor_strict _ _ v hv.1 hv.2)
    (expand_preserves_degenerate w.j w.st.higher w.st.unit (supported_word ⟨hu,len⟩))

theorem windowTaylor_unary (x : Letters k I) :
    P.windowTaylor t w (letter x) = P.windowUnary t w x := by
  rw [windowTaylor,LinearMap.comp_apply,← LinearMap.comp_apply (expand w.j) letter,
    Model.expand_letter,LinearMap.comp_apply,cutTaylor_unary]
  rfl

theorem windowTaylor_chain :
    (P.windowTaylor t w).comp N.b = ((P.cutTaylor c t).comp E.b).comp (expand w.j) := by
  have h : ((P.windowTaylor t w).comp N.b).comp (expand w.proj.f) =
      (P.cutTaylor c t).comp E.b := by
    rw [LinearMap.comp_assoc,w.proj.amap,← LinearMap.comp_assoc,windowTaylor_projection]
  rw [← h,LinearMap.comp_assoc _ (expand w.proj.f),w.pj,LinearMap.comp_id]

theorem windowTaylor_equation :
    (P.windowTaylor t w).comp N.b =
      -((P.truncD c).comp (P.windowTaylor t w)) + quadratic N.g (P.windowTaylor t w) := by
  rw [windowTaylor_chain,cutTaylor_equation,LinearMap.add_comp,LinearMap.neg_comp,
    LinearMap.comp_assoc,windowTaylor,quadratic,quadratic,conv_pre _ _ _ (expand_is_coalgebra w.j),
    LinearMap.comp_assoc,parity_expand w.gr,LinearMap.comp_assoc]

#print axioms windowTaylor_grade
#print axioms windowTaylor_strict
#print axioms windowTaylor_unary
#print axioms windowTaylor_equation
end HigherReconstruction.HHBarMap.DGSide


