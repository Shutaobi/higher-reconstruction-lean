import HigherReconstruction.HHBarWindowModel

/-!
# §4: nested windows and naturality of the good-quotient comparison

The transition between reindexed windows is intrinsic: it is the unique
linear map compatible with projection from E. The graded section used
to write its formula need not commute with the codifferential.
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
variable {c} {b q r s : ℤ} {I J K : Type u}
  {N : Model k I R} {L : Model k J R} {O : Model k K R}
  (w : Window E N q) (v : Window E L r) (z : Window E O s)


include w in
theorem window_cancel {F G : Words k I →ₗ[k] X}
    (e : F.comp (expand w.proj.f) = G.comp (expand w.proj.f)) : F = G := by
  calc
    F = (F.comp (expand w.proj.f)).comp (expand w.j) := by
      rw [LinearMap.comp_assoc,w.pj,LinearMap.comp_id]
    _ = G := by rw [e,LinearMap.comp_assoc,w.pj,LinearMap.comp_id]

theorem window_proj_stage :
    (expand w.proj.f).comp (stage E.g q) = expand w.proj.f := by
  rw [← w.jp,← LinearMap.comp_assoc,w.pj,LinearMap.id_comp]

theorem window_proj_stage_mono (h : q ≤ r) :
    (expand v.proj.f).comp (stage E.g q) = expand v.proj.f := by
  calc
    _ = ((expand v.proj.f).comp (stage E.g r)).comp (stage E.g q) := by
      rw [window_proj_stage]
    _ = _ := by rw [LinearMap.comp_assoc,(stages_comp E.g q r h).1,window_proj_stage]

noncomputable def windowBetween : Words k I →ₗ[k] Words k J :=
  (expand v.proj.f).comp (expand w.j)

theorem windowBetween_projection (h : q ≤ r) :
    (windowBetween w v).comp (expand w.proj.f) = expand v.proj.f := by
  rw [windowBetween,LinearMap.comp_assoc,w.jp,window_proj_stage_mono v h]

theorem windowBetween_unique (h : q ≤ r) (F : Words k I →ₗ[k] Words k J)
    (e : F.comp (expand w.proj.f) = expand v.proj.f) : F = windowBetween w v := by
  apply window_cancel w
  rw [e,windowBetween_projection w v h]

theorem windowBetween_surjective (h : q ≤ r) :
    Function.Surjective (windowBetween w v) := by
  intro x
  refine ⟨expand w.proj.f (expand v.j x),?_⟩
  rw [← LinearMap.comp_apply (windowBetween w v),windowBetween_projection w v h,
    ← LinearMap.comp_apply (expand v.proj.f),v.pj,LinearMap.id_apply]

theorem windowBetween_id : windowBetween w w = LinearMap.id := w.pj

theorem windowBetween_comp (h : q ≤ r) (h' : r ≤ s) :
    (windowBetween v z).comp (windowBetween w v) = windowBetween w z := by
  apply windowBetween_unique w z (h.trans h')
  rw [LinearMap.comp_assoc,windowBetween_projection w v h,windowBetween_projection v z h']

theorem windowBetween_chain (h : q ≤ r) :
    L.b.comp (windowBetween w v) = (windowBetween w v).comp N.b := by
  apply window_cancel w
  rw [LinearMap.comp_assoc,windowBetween_projection w v h,v.proj.amap,
    LinearMap.comp_assoc,w.proj.amap,← LinearMap.comp_assoc,
    windowBetween_projection w v h]

theorem windowBetween_coal : Coal (windowBetween w v) :=
  Coal.comp (expand_is_coalgebra w.j) (expand_is_coalgebra v.proj.f)

variable (w₁ : Window E N (c-1)) (w₂ : Window E L (b-1))

theorem windowTaylor_natural (h : c ≤ b) :
    (P.cutMap h).toLinearMap.comp (P.windowTaylor t w₁) =
      (P.windowTaylor t w₂).comp (windowBetween w₁ w₂) := by
  apply window_cancel w₁
  rw [LinearMap.comp_assoc,windowTaylor_projection,LinearMap.comp_assoc,
    windowBetween_projection w₁ w₂ (by omega),windowTaylor_projection]
  exact LinearMap.ext (P.cutTaylor_natural t h)

theorem windowUnary_natural (h : c ≤ b) (x : Letters k I) :
    P.cutMap h (P.windowUnary t w₁ x) =
      P.windowUnary t w₂ (unary w₂.proj.f (unary w₁.j x)) := by
  have e := LinearMap.congr_fun (P.windowTaylor_natural t w₁ w₂ h) (letter x)
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,windowTaylor_unary,
    LinearMap.comp_apply,windowBetween,LinearMap.comp_apply,
    ← LinearMap.comp_apply (expand w₁.j) letter,Model.expand_letter,LinearMap.comp_apply,
    ← LinearMap.comp_apply (expand w₂.proj.f) letter,Model.expand_letter,LinearMap.comp_apply,
    windowTaylor_unary] at e
  exact e

#print axioms windowBetween_comp
#print axioms windowBetween_chain
#print axioms windowBetween_coal
#print axioms windowTaylor_natural
#print axioms windowUnary_natural
end HigherReconstruction.HHBarMap.DGSide


