import HigherReconstruction.GCChange

/-!
# Closed two-sided ideals of the completed free algebra and coordinate transport
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

structure Closed (I : Submodule k (Free k J)) : Prop where
  left : ∀ x y, y ∈ I → x*y ∈ I
  right : ∀ x y, x ∈ I → x*y ∈ I
  complete : ∀ x, (∀ n : ℕ, ∃ y ∈ I, Van n (x-y)) → x ∈ I

def inSeries (I : Submodule k (Free k J)) : Submodule k (Series k J) :=
  Submodule.map (valid k J).subtype I

omit [Fintype J] in
theorem inSeries_iff {I : Submodule k (Free k J)} {x : Free k J} :
    (asFormal x).val ∈ inSeries I ↔ x ∈ I := by
  change (∃ y, y ∈ I ∧ (asFormal y).val = (asFormal x).val) ↔ _
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  exact (show y=x from Subtype.ext he) ▸ hy

namespace Closed
variable {I : Submodule k (Free k J)} (h : Closed I)

omit [Fintype J] in
include h in
theorem in_series : ClosedIdeal (order J) (inSeries I) where
  graded := by rintro _ ⟨x,_,rfl⟩;exact x.property
  left := by
    rintro P _ hp ⟨y,hy,rfl⟩
    let x : Free k J := (⟨P,hp⟩ : Formal k J)
    exact inSeries_iff.mpr (h.left x y hy)
  right := by
    rintro _ Q ⟨x,hx,rfl⟩ hq
    let y : Free k J := (⟨Q,hq⟩ : Formal k J)
    exact inSeries_iff.mpr (h.right x y hx)
  closed := by
    intro P hp he
    let x : Free k J := (⟨P,hp⟩ : Formal k J)
    apply (inSeries_iff (x:=x)).mpr
    apply h.complete
    intro n
    obtain ⟨_,⟨y,hy,rfl⟩,hz⟩ := he n
    refine ⟨y,hy,?_⟩
    intro w hw
    have hs := hz w hw
    rw [weightLength] at hs
    rw [map_sub,sub_eq_zero]
    exact hs.symm

include h in
theorem preimage (F : Free k K ≃ₐ[k] Free k J) :
    Closed (I.comap F.toLinearMap) where
  left := by
    intro x y hy
    change F (x*y) ∈ I
    rw [map_mul]
    exact h.left _ _ hy
  right := by
    intro x y hx
    change F (x*y) ∈ I
    rw [map_mul]
    exact h.right _ _ hx
  complete := by
    intro x hx
    apply h.complete (F x)
    intro n
    obtain ⟨y,hy,hv⟩ := hx n
    exact ⟨F y,hy,by rw [←map_sub];exact change_order F hv⟩

end Closed

def Jsub (W : Series k J) : Submodule k (Free k J) := relations W

omit [Fintype J] in
theorem J_closed (W : Series k J) : Closed (Jsub W) where
  left x y hy := (relations_two W).left x y hy
  right x y hx := (relations_two W).right x y hx
  complete := by
    intro x h
    apply (jac_closed (order J) W).closed (asFormal x).val (asFormal x).property
    intro n
    obtain ⟨y,hy,hv⟩ := h n
    refine ⟨(asFormal y).val,hy,?_⟩
    intro w hw
    rw [weightLength]
    have he := hv w hw
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).symm

#print axioms J_closed
#print axioms Closed.in_series
#print axioms Closed.preimage
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
