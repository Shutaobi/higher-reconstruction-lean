import HigherReconstruction.DiagonalBRTVSlice

/-!
The genuine supported cut before the proof forgets its labels.
Keep each chosen compatible object pair of the original route in
the single cut route. No equality of actions or extra functor is assumed.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] {S : Type w}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

namespace Slice
variable {C D : Category.{u,v,w} k} {L M : Table.{u,v,w} k S}

/-- The label-preserving form of Slice.path. -/
theorem path_carried (h : L.Path M) :
    ∃ q : Route (Category.mk S L) (Category.mk S M), ∀ j : S, q.carries j j := by
  induction h with
  | @right A B F =>
    let e : QuasiEquivalence (Category.mk S A) (Category.mk S B) :=
      ⟨⟨id,F⟩,fun y => ⟨y,⟨Table.Match.refl _ y⟩⟩⟩
    exact ⟨Route.forward e,fun j => ⟨Table.Match.refl B j⟩⟩
  | symm _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q.symm,hq⟩
  | trans _ _ ih jh =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨q',hq'⟩ := jh
    exact ⟨q.trans q',fun j => ⟨j,hq j,hq' j⟩⟩

/-- The same shared-label cut construction as Slice.restrict, retaining
all named compatible pairs in one route, including the marked residue
and any already selected image of the twist. -/
theorem restrict_carried (r : Route C D) (P : C.Obj → Prop) (Q : D.Obj → Prop)
    (h : ∀ x y, r.carries x y → (P x ↔ Q y)) :
    ∃ rq : Route (cut C P) (cut D Q),
      ∀ (x : Subtype P) (y : Subtype Q), r.carries x.val y.val → rq.carries x y := by
  let J := {v : Subtype P × Subtype Q // r.carries v.1.val v.2.val}
  let l : J → Subtype P := fun t => t.val.1
  let g : J → Subtype Q := fun t => t.val.2
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,hy⟩ := r.total.1 x.val
    exact ⟨⟨(x,⟨y,(h _ _ hy).mp x.property⟩),hy⟩,rfl⟩
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := r.total.2 y.val
    exact ⟨⟨(⟨x,(h _ _ hx).mpr y.property⟩,y),hx⟩,rfl⟩
  have t := r.restrict (fun j => (l j).val) (fun j => (g j).val) (fun j => j.property)
  let a := cover (cut C P) l hl
  let b := cover (cut D Q) g hg
  obtain ⟨u,hu⟩ := path_carried t
  refine ⟨(Route.forward a).symm.trans (u.trans (.forward b)),?_⟩
  intro x y e
  let j : J := ⟨(x,y),e⟩
  change ∃ j₀ : J, Nonempty ((cut C P).dg.Match (l j₀) x) ∧
    ∃ j₁ : J, u.carries j₀ j₁ ∧ Nonempty ((cut D Q).dg.Match (g j₁) y)
  exact ⟨j,⟨Table.Match.refl (cut C P).dg x⟩,j,hu j,⟨Table.Match.refl (cut D Q).dg y⟩⟩

#print axioms path_carried
#print axioms restrict_carried
end Slice
end HigherReconstruction.PointRecovery.Morita
end
