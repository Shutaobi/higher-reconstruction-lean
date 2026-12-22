import HigherReconstruction.DiagonalBRTVSlice
import HigherReconstruction.DiagonalBRTVHull

/-! Restrict one given whole dg route using all of its compatible
pairs as the common label set. The actual full Hom tables are
restricted by the same path; the single resulting route retains
every specified compatible pair, not one pair at a time. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k]
set_option maxRecDepth 4700

namespace Slice
variable {S : Type w} {L M : Table.{u,v,w} k S}

theorem path_carries_all_labels31 (h : L.Path M) :
    ∃ r : Route (Category.mk S L) (Category.mk S M), ∀ i : S, r.carries i i := by
  induction h with
  | @right A B F =>
    let q : QuasiEquivalence (Category.mk S A) (Category.mk S B) :=
      ⟨⟨id,F⟩,fun y => ⟨y,⟨Table.Match.refl _ _⟩⟩⟩
    exact ⟨Route.forward q, fun i => ⟨Table.Match.refl _ i⟩⟩
  | symm _ ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨r.symm,hr⟩
  | trans _ _ ih jh =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := jh
    exact ⟨r.trans s,fun i => ⟨i,hr i,hs i⟩⟩

variable {C D : Category.{u,v,w} k}
abbrev MatchingPairs31 (r : Route C D) (P : C.Obj → Prop) (Q : D.Obj → Prop) :=
  {v : Subtype P × Subtype Q // r.carries v.1.val v.2.val}

theorem matchingPairsHomPath31 (r : Route C D) (P : C.Obj → Prop) (Q : D.Obj → Prop) :
    ((cut C P).dg.full (fun j : MatchingPairs31 r P Q => j.val.1)).Path
      ((cut D Q).dg.full (fun j : MatchingPairs31 r P Q => j.val.2)) :=
  r.restrict (fun j : MatchingPairs31 r P Q => j.val.1.val)
    (fun j => j.val.2.val) (fun j => j.property)

theorem restrict_carries_all31 (r : Route C D) (P : C.Obj → Prop) (Q : D.Obj → Prop)
    (h : ∀ x y, r.carries x y → (P x ↔ Q y)) :
    ∃ r' : Route (cut C P) (cut D Q),
      ∀ (x : Subtype P) (y : Subtype Q), r.carries x.val y.val → r'.carries x y := by
  let J := MatchingPairs31 r P Q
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
  obtain ⟨t,ht⟩ := path_carries_all_labels31 (matchingPairsHomPath31 r P Q)
  let A := cover (cut C P) l hl
  let B := cover (cut D Q) g hg
  refine ⟨(Route.forward A).symm.trans (t.trans (.forward B)),?_⟩
  intro x y hxy
  let j : J := ⟨(x,y),hxy⟩
  have ha : (Route.forward A).carries j x := ⟨Table.Match.refl _ x⟩
  have hb : (Route.forward B).carries j y := ⟨Table.Match.refl _ y⟩
  exact ⟨j,ha,j,ht j,hb⟩

#print axioms path_carries_all_labels31
#print axioms matchingPairsHomPath31
#print axioms restrict_carries_all31
end Slice

namespace Route
variable {C D : Category.{u,v,w} k} (r : Route C D)

theorem onHullCarryingAll31 {K : C.Obj} {T : D.Obj} (hK : r.carries K T) :
    ∃ r' : Route (C.hull K) (D.hull T),
      ∀ (x : (C.hull K).Obj) (y : (D.hull T).Obj),
        r.carries x.val y.val → r'.carries x y :=
  Slice.restrict_carries_all31 r _ _ (fun _ _ h => r.hull_iff hK h)

#print axioms onHullCarryingAll31
end Route
end HigherReconstruction.PointRecovery.Morita
end
