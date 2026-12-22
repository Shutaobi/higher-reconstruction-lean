import HigherReconstruction.DiagonalBRTVSlice

/-! The original common-label full cut remembers one specified matched
pair. The intermediate category and both cover functors are the same
ones as in Slice.restrict. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {C D : Category.{u,v,w} k} {L M : Table.{u,v,w} k S}

theorem path_carries_label31 (h : L.Path M) (i : S) :
    ∃ r : Route (Category.mk S L) (Category.mk S M), r.carries i i := by
  induction h with
  | @right A B F =>
    let q : QuasiEquivalence (Category.mk S A) (Category.mk S B) :=
      ⟨⟨id,F⟩,fun y => ⟨y,⟨Table.Match.refl _ _⟩⟩⟩
    exact ⟨Route.forward q, ⟨Table.Match.refl _ i⟩⟩
  | symm _ ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨r.symm,hr⟩
  | trans _ _ ih jh =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := jh
    exact ⟨r.trans s,⟨i,hr,hs⟩⟩

theorem restrict_carries_label31 (r : Route C D) (P : C.Obj → Prop) (Q : D.Obj → Prop)
    (h : ∀ x y, r.carries x y → (P x ↔ Q y))
    (x : Subtype P) (y : Subtype Q) (hxy : r.carries x.val y.val) :
    ∃ r' : Route (cut C P) (cut D Q), r'.carries x y := by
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
  let j : J := ⟨(x,y),hxy⟩
  have ht := r.restrict (fun t => (l t).val) (fun t => (g t).val) (fun t => t.property)
  obtain ⟨t,hm⟩ := path_carries_label31 ht j
  let a := cover (cut C P) l hl
  let b := cover (cut D Q) g hg
  have ha : (Route.forward a).carries j x := ⟨Table.Match.refl _ x⟩
  have hb : (Route.forward b).carries j y := ⟨Table.Match.refl _ y⟩
  exact ⟨(Route.forward a).symm.trans (t.trans (.forward b)), ⟨j,ha,j,hm,hb⟩⟩

#print axioms path_carries_label31
#print axioms restrict_carries_label31
end HigherReconstruction.PointRecovery.Morita.Slice
end
