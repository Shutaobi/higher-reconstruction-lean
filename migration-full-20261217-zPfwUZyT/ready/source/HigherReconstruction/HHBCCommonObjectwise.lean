import HigherReconstruction.HHBCCornerUnit
import HigherReconstruction.DiagonalSelectedObjectwise
/-! The two literal corners of one selected objectwise table. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
universe u
variable {k A O : Type u} [Field k] {H : Incidence A O}
  {g : A → ℤ} {unit : O → A} {m : Ops k A}

namespace Objectwise

theorem corner_closed (D : Objectwise H g unit m) (t : O) :
    Corner.Closed H H t m := by
  have p (w : List (HomLabel H t t)) : H.Path t t (w.map Subtype.val) := by
    induction w with
    | nil => exact Incidence.Path.nil t
    | cons a w ih => exact Incidence.Path.cons a.property.1 a.property.2 ih
  intro w x hx
  exact D.typed (p w) x hx

def corner_unit (D : Objectwise H g unit m) (t : O) : HomLabel H t t :=
  ⟨unit t,D.unit_src t,D.unit_tgt t⟩

theorem corner_unit_degree (D : Objectwise H g unit m) (t : O) :
    (g ∘ Subtype.val) (D.corner_unit t) = -1 := D.unit_degree t

theorem corner_identity_laws (D : Objectwise H g unit m) (t : O) :
    (∀ x : HomLabel H t t, atObject H t m [D.corner_unit t,x] = -Finsupp.single x 1) ∧
    (∀ x : HomLabel H t t, atObject H t m [x,D.corner_unit t] =
      koszulSign k (g x.val) • Finsupp.single x 1) ∧
    (∀ w, D.corner_unit t ∈ w → w.length ≠ 2 → atObject H t m w = 0) := by
  have L (x : HomLabel H t t) : m [(D.corner_unit t).val,x.val] =
      (-1:k) • Finsupp.single x.val 1 := by
    have e := D.lunit x.val
    rw [x.property.1] at e
    simpa [corner_unit,Finsupp.smul_single] using e
  have R (x : HomLabel H t t) : m [x.val,(D.corner_unit t).val] =
      koszulSign k (g x.val) • Finsupp.single x.val 1 := by
    have e := D.runit x.val
    rw [x.property.2] at e
    simpa [corner_unit,Finsupp.smul_single] using e
  obtain ⟨l,r,z⟩ := Corner.signed_unit H t m (D.corner_closed t) (D.corner_unit t)
    (fun _ => (-1:k)) (fun x => koszulSign k (g x.val)) L R
      (fun w hw hn => D.vanish w ⟨t,hw⟩ hn)
  exact ⟨fun x => by rw [l,neg_one_smul],r,z⟩

theorem two_corners (D : Objectwise H g unit m) (e t : O) :
    Minimal (g ∘ (Subtype.val : HomLabel H e e → A)) (atObject H e m) ∧
    Minimal (g ∘ (Subtype.val : HomLabel H t t → A)) (atObject H t m) :=
  ⟨Corner.minimal H e g m (D.corner_closed e) D.minimal,
   Corner.minimal H t g m (D.corner_closed t) D.minimal⟩
#print axioms corner_closed
#print axioms corner_identity_laws
#print axioms two_corners
end Objectwise
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
