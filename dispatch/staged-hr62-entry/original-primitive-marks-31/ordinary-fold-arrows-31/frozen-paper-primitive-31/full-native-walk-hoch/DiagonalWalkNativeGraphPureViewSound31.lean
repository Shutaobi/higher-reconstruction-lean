import HigherReconstruction.DiagonalWalkNativeGraphPureView31

/-! A successful pure-word view preserves the entire original word,
including all homogeneous entries and labels. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable (F : L.Embedding M) {a b : S} {c d : T}
set_option maxHeartbeats 1360000
set_option synthInstance.maxHeartbeats 147000

def NativeGraphLeftViewSound31 : (x : S ⊕ T) → Walk (Table.Graph.glue F) (.inl a) x → Prop
  | .inl b,w => ∀ u : Walk L a b,
      nativeGraphLeftView31 F w=some u → w=u.map (Table.Graph.left F)
  | .inr _,_ => True

def NativeGraphRightViewSound31 : (x : S ⊕ T) → Walk (Table.Graph.glue F) (.inr c) x → Prop
  | .inl _,_ => True
  | .inr d,w => ∀ u : Walk M c d,
      nativeGraphRightView31 F w=some u → w=u.map (Table.Graph.right F)

theorem nativeGraphLeftView_sound31 {x : S ⊕ T} (w : Walk (Table.Graph.glue F) (.inl a) x) :
    NativeGraphLeftViewSound31 F x w := by
  induction w with
  | nil =>
      intro u h
      have e : Walk.nil (L:=L) a=u := Option.some.inj h
      subst u
      rfl
  | @cons y z p e w ih =>
      cases y <;> cases z
      · intro u h
        change (nativeGraphLeftView31 F w).map (Walk.cons e)=some u at h
        cases hw : nativeGraphLeftView31 F w with
        | none => simp [hw] at h
        | some v =>
            have hu : Walk.cons e v=u := Option.some.inj (by simpa only [hw,Option.map_some] using h)
            subst u
            exact congrArg (Walk.cons e) (ih v hw)
      · trivial
      · intro u h
        cases h
      · trivial

theorem nativeGraphRightView_sound31 {x : S ⊕ T} (w : Walk (Table.Graph.glue F) (.inr c) x) :
    NativeGraphRightViewSound31 F x w := by
  induction w with
  | nil =>
      intro u h
      have e : Walk.nil (L:=M) c=u := Option.some.inj h
      subst u
      rfl
  | @cons y z p e w ih =>
      cases y <;> cases z
      · trivial
      · intro u h
        cases h
      · trivial
      · intro u h
        change (nativeGraphRightView31 F w).map (Walk.cons e)=some u at h
        cases hw : nativeGraphRightView31 F w with
        | none => simp [hw] at h
        | some v =>
            have hu : Walk.cons e v=u := Option.some.inj (by simpa only [hw,Option.map_some] using h)
            subst u
            exact congrArg (Walk.cons e) (ih v hw)

theorem nativeGraphLeftView_read31
    (w : Walk (Table.Graph.glue F) (.inl a) (.inl b)) (u : Walk L a b)
    (h : nativeGraphLeftView31 F w=some u) : w=u.map (Table.Graph.left F) :=
  nativeGraphLeftView_sound31 F w u h

theorem nativeGraphRightView_read31
    (w : Walk (Table.Graph.glue F) (.inr c) (.inr d)) (u : Walk M c d)
    (h : nativeGraphRightView31 F w=some u) : w=u.map (Table.Graph.right F) :=
  nativeGraphRightView_sound31 F w u h

#print axioms nativeGraphLeftView_sound31
#print axioms nativeGraphRightView_sound31
#print axioms nativeGraphLeftView_read31
#print axioms nativeGraphRightView_read31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
