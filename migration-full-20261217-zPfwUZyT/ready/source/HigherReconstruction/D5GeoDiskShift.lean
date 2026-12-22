import HigherReconstruction.D5GeoDiskReduction

/-!
Choice-free reduction: the arbitrary odd unit is adjusted after
specialization of the marks, the bivalent corner is lifted, and its
bimodule image is identified in the literal reduction of W.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open Parity
namespace Fold

namespace Special

theorem rebase_unit (ρ : Special X Y) (α : S ≃ₐ[K] S) (e : R) (w : W)
    (g : OddUnit (Y.relabel α) ((ρ.rebase α).f e) ((ρ.rebase α).r w)) :
    Nonempty (OddUnit Y (ρ.f e) (ρ.r w)) := by
  have eq : Y.i (ρ.f e) = (Y.relabel α).i ((ρ.rebase α).f e) := by
    rw [← ρ.square,← (ρ.rebase α).square]
    rfl
  exact ⟨⟨g.odd,by rw [eq]; exact g.corner,g.v,g.inverse,
    by rw [eq]; exact g.support,by rw [eq]; exact g.vw,by rw [eq]; exact g.wv⟩⟩

end Special
end Fold
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry

namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open Transfer
variable {c : K} {P W W' : Type u} [Ring P] [Algebra K P]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {D : Diagram (0 : Weyl.Vec K) P} {X : Fold K (Quot c) W} {Y : Fold K P W'}
    {ρ : Fold.Special X Y}

theorem shift_and_image (p : Presented D) (hilb : MOV.Hilbert D)
    (d : ρ.Realizes (parameter c)) (row : Odd.Row K (second c))
    (h : W'ˣ) (odd : h.val ∈ Y.B) :
    ∃ w : W, w ∈ X.B ∧ Supported (X.i (second c)) w ∧
      Nonempty (OddUnit Y (ρ.f (second c)) (ρ.r w)) ∧
      Module.finrank K ((X.sandwiches w).map ρ.r.toLinearMap) = 49 := by
  letI := Length.finite p
  obtain ⟨α,onto,v,_⟩ := even_adjust p d
  let Y' := Y.relabel α
  let τ := ρ.rebase α
  have e : τ.f (second c)=D.E 1 := v 1
  obtain ⟨k,ko,comm⟩ := MOV.unmarked_shift hilb (Relabel.simultaneous p) Y' h odd
  have ek : Y'.i (τ.f (second c))*k.val=k.val*Y'.i (τ.f (second c)) := by
    rw [e]; exact comm
  have reg : ∀ y, second c*y=y → parameter c*y=0 → y=0 :=
    fun y hy hz => row.regular y hy (by rw [parameter_apply] at hz; exact hz)
  obtain ⟨w,wo,sw,hw⟩ := (d.rebase α).lift_shift (second c) (second_square c) reg k ko ek
  refine ⟨w,wo,sw,ρ.rebase_unit α _ _ ?_,?_⟩
  · change OddUnit Y' (τ.f (second c)) (τ.r w)
    rw [hw]
    exact Y'.specialUnit _ (by rw [← map_mul,second_square]) k ko ek
  · change Module.finrank K ((X.sandwiches w).map τ.r.toLinearMap)=49
    rw [Fold.image_dim τ.r τ.f onto τ.square w k ko _ hw,e]
    exact (special_counts p hilb).2.2.2

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
