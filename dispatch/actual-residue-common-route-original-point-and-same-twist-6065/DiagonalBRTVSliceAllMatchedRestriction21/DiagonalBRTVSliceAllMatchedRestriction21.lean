import HigherReconstruction.DiagonalBRTVSliceMarkedRestriction31

/-! The common-label cut retains all given matched pairs in one
route. The projections and the common path are those used by the
existing single-pair restriction, not different choices per mark. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {C D : Category.{u,v,w} k} {L M : Table.{u,v,w} k S}

theorem path_carries_allLabels21 (h : L.Path M) :
    ∃ r : Route (Category.mk S L) (Category.mk S M), ∀ i : S, r.carries i i := by
  induction h with
  | @right A B F =>
    let q : QuasiEquivalence (Category.mk S A) (Category.mk S B) :=
      ⟨⟨id,F⟩,fun y => ⟨y,⟨Table.Match.refl _ _⟩⟩⟩
    exact ⟨Route.forward q, fun i => ⟨Table.Match.refl _ i⟩⟩
  | symm _ ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨r.symm,fun i => hr i⟩
  | trans _ _ ih jh =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := jh
    exact ⟨r.trans s,fun i => ⟨i,hr i,hs i⟩⟩

theorem restrict_carries_allPairs21 (r : Route C D) (P : C.Obj → Prop) (Q : D.Obj → Prop)
    (h : ∀ x y, r.carries x y → (P x ↔ Q y)) :
    ∃ r' : Route (cut C P) (cut D Q),
      ∀ (x : Subtype P) (y : Subtype Q), r.carries x.val y.val → r'.carries x y := by
  let J := {v : Subtype P × Subtype Q // r.carries v.1.val v.2.val}
  let l : J → Subtype P := fun t => t.val.1
  let g : J → Subtype Q := fun t => t.val.2
  have hl : Function.Surjective l := by
    intro X
    obtain ⟨Y,hY⟩ := r.total.1 X.val
    exact ⟨⟨(X,⟨Y,(h _ _ hY).mp X.property⟩),hY⟩,rfl⟩
  have hg : Function.Surjective g := by
    intro Y
    obtain ⟨X,hX⟩ := r.total.2 Y.val
    exact ⟨⟨(⟨X,(h _ _ hX).mpr Y.property⟩,Y),hX⟩,rfl⟩
  have ht := r.restrict (fun t => (l t).val) (fun t => (g t).val) (fun t => t.property)
  obtain ⟨t,hm⟩ := path_carries_allLabels21 ht
  let a := cover (cut C P) l hl
  let b := cover (cut D Q) g hg
  refine ⟨(Route.forward a).symm.trans (t.trans (.forward b)),?_⟩
  intro x y hxy
  let j : J := ⟨(x,y),hxy⟩
  have ha : (Route.forward a).carries j x := ⟨Table.Match.refl _ x⟩
  have hb : (Route.forward b).carries j y := ⟨Table.Match.refl _ y⟩
  exact ⟨j,ha,j,hm j,hb⟩

#print axioms path_carries_allLabels21
#print axioms restrict_carries_allPairs21
end HigherReconstruction.PointRecovery.Morita.Slice
end
