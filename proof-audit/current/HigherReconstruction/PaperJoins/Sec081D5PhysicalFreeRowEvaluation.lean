import HigherReconstruction.GKExtended
import HigherReconstruction.D5GeoCechColumnQuotient
import HigherReconstruction.D5GeoCechDualColumns

set_option autoImplicit false

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Cech Moment Moment.Transfer
universe u

/-- Right multiplication on an actual vertex-homogeneous row gives identity
on its own evaluated sections, without assuming a comparison of projectors. -/
theorem sectionFromFixedRow22
    {B R Γ U : Type u} [CommRing B] [CommRing R] [Ring Γ] [Algebra B Γ]
    [AddCommGroup U] [Module R U] (e₀ e : Γ) (he : e*e=e)
    (ev : Γ →+* (Module.End R U)ᵐᵒᵖ) (freeOne : U)
    (x : Time.fixed (R:=B) e₀ e) :
    (ev e).unop ((ev x.val).unop freeOne) = (ev x.val).unop freeOne := by
  have h := (Time.mem_fixed (R:=B) e₀ e x.val).mp x.property
  have hx : x.val*e = x.val := calc
    x.val*e = (e₀*x.val*e)*e := congrArg (fun y : Γ => y*e) h.symm
    _ = (e₀*x.val)*(e*e) := mul_assoc _ _ _
    _ = x.val := by rw [he,h]
  have a := congrArg (fun z : Γ => (ev z).unop freeOne) hx
  change (ev (x.val * e)).unop freeOne = (ev x.val).unop freeOne at a
  rw [ev.map_mul] at a
  exact a

/-- The physical free row of End_R(U)^op *on the original U*. Its inverse
is the rank-one endomorphism m ↦ p₀(m) • y. No nonfree vertex equation
or preassigned ring equivalence enters this identification. -/
def physicalFreeRowEquiv22
    {R U : Type u} [CommRing R] [AddCommGroup U] [Module R U]
    (j₀ : R →ₗ[R] U) (p₀ : U →ₗ[R] R) (split : p₀.comp j₀ = LinearMap.id) :
    Time.fixed (R:=R) (MulOpposite.op (j₀.comp p₀)) (1 : (Module.End R U)ᵐᵒᵖ) ≃ₗ[R] U where
  toFun x := x.val.unop (j₀ 1)
  invFun y := ⟨MulOpposite.op (p₀.smulRight y), by
    apply (Time.mem_fixed (R:=R) _ _ _).mpr
    rw [mul_one]
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro m
    change p₀ (j₀ (p₀ m)) • y = p₀ m • y
    have h : p₀ (j₀ (p₀ m)) = p₀ m := DFunLike.congr_fun split (p₀ m)
    rw [h]⟩
  left_inv x := by
    apply Subtype.ext
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro m
    have h := (Time.mem_fixed (R:=R) _ _ x.val).mp x.property
    rw [mul_one] at h
    have a := congrArg (fun z : (Module.End R U)ᵐᵒᵖ => z.unop m) h
    change x.val.unop (j₀ (p₀ m)) = x.val.unop m at a
    change p₀ m • x.val.unop (j₀ 1) = x.val.unop m
    have h₀ : p₀ m • j₀ 1 = j₀ (p₀ m) := by
      simpa only [smul_eq_mul, mul_one] using (j₀.map_smul (p₀ m) (1:R)).symm
    calc
      _ = x.val.unop (p₀ m • j₀ 1) := (x.val.unop.map_smul _ _).symm
      _ = x.val.unop (j₀ (p₀ m)) := congrArg x.val.unop h₀
      _ = _ := a
  right_inv y := by
    change p₀ (j₀ (1:R)) • y = y
    have h : p₀ (j₀ (1:R)) = 1 := DFunLike.congr_fun split 1
    rw [h, one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A lift of a section of an independently named summand in the original
homogeneous row gives precisely the input consumed by sixReadsOnOriginal22. -/
theorem sixDiagonalsFromSourceRows22
    {B R Γ U : Type u} [CommRing B] [CommRing R] [Ring Γ] [Algebra B Γ]
    [AddCommGroup U] [Module R U] {b : Weyl.Vec B} (H : Extending.Extended b Γ)
    (ev : Γ →+* (Module.End R U)ᵐᵒᵖ) (freeOne : U)
    (C : Option _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V → Type u) (inc : ∀ i, C i → U)
    (rows : ∀ i y, ∃ x : Time.fixed (R:=B) (H.E none) (H.E i),
      (ev x.val).unop freeOne = inc i y) :
    ∀ i y, (ev (H.E i)).unop (inc i y) = inc i y := by
  intro i y
  obtain ⟨x,hx⟩ := rows i y
  have idem : H.E i * H.E i = H.E i := by
    simpa only [if_pos rfl] using H.ortho i i
  rw [← hx]
  exact sectionFromFixedRow22 (H.E none) (H.E i) idem ev freeOne x

#print axioms sectionFromFixedRow22
#print axioms physicalFreeRowEquiv22
#print axioms sixDiagonalsFromSourceRows22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Cech
universe v

/-- Every section of the *actual* split component has a specified lift in
the source row: x_y is op(m ↦ p₀(m) • j(y)). This is not a lifting
assumption, and the proof works on every open with its given module. -/
theorem rankOneOriginalVertexLift22
    {R U N : Type v} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup N] [Module R N]
    (j₀ : R →ₗ[R] U) (p₀ : U →ₗ[R] R) (h₀ : p₀.comp j₀ = LinearMap.id)
    (j : N →ₗ[R] U) (p : U →ₗ[R] N) (hj : p.comp j = LinearMap.id) (y : N) :
    ∃ x : Time.fixed (R:=R) (MulOpposite.op (j₀.comp p₀)) (MulOpposite.op (j.comp p)),
      x.val.unop (j₀ 1) = j y := by
  let a : Module.End R U := p₀.smulRight (j y)
  refine ⟨⟨MulOpposite.op a, ?_⟩, ?_⟩
  · apply (Time.mem_fixed (R:=R) _ _ _).mpr
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro m
    change j (p (p₀ (j₀ (p₀ m)) • j y)) = p₀ m • j y
    have h : p₀ (j₀ (p₀ m)) = p₀ m := DFunLike.congr_fun h₀ (p₀ m)
    have hh : p (j y) = y := DFunLike.congr_fun hj y
    rw [h, p.map_smul, hh, j.map_smul]
  · change p₀ (j₀ (1:R)) • j y = j y
    have h : p₀ (j₀ (1:R)) = 1 := DFunLike.congr_fun h₀ 1
    rw [h, one_smul]

#print axioms rankOneOriginalVertexLift22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
