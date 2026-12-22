import HigherReconstruction.DiagonalWalkNativeGraphMixedShape31

/-! The original mixed-shape decoder is sound. This is literal
label/degree reindexing, not an equivalence of dg categories yet. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) {c : T}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 152000

def NativeGraphMixedViewSound31 : (x : S ⊕ T) → NativeHochShape31 (S ⊕ T) (.inr c) x → Prop
  | .inl _,s => ∀ m, nativeGraphMixedShapeView31 s=some m → s=nativeGraphMixedShapeOfData31 F m
  | .inr _,s => ∀ z, (nativeGraphMixedShapeView31 s).down=some z →
      s=nativeHochShapeMap31 (Table.Graph.right F) z

theorem nativeGraphMixedShapeView_sound31 {x : S ⊕ T}
    (s : NativeHochShape31 (S ⊕ T) (.inr c) x) :
    NativeGraphMixedViewSound31 F x s := by
  induction s with
  | nil =>
      intro z h
      have e : NativeHochShape31.nil c=z := Option.some.inj h
      subst z
      rfl
  | @cons y z p v ih =>
      cases y <;> cases z
      · intro m h
        change (nativeGraphMixedShapeView31 v).map (NativeGraphMixedShapeData31.cons p)=some m at h
        cases hv : nativeGraphMixedShapeView31 v with
        | none => simp [hv] at h
        | some d =>
            have hd : NativeGraphMixedShapeData31.cons p d=m :=
              Option.some.inj (by simpa only [hv,Option.map_some] using h)
            subst m
            exact congrArg (NativeHochShape31.cons p) (ih d hv)
      · intro q h
        cases h
      · intro m h
        change (nativeGraphMixedShapeView31 v).down.map (fun t => ⟨_,_,p,.nil _,t⟩)=some m at h
        cases hv : (nativeGraphMixedShapeView31 v).down with
        | none => simp [hv] at h
        | some d =>
            have hd : (⟨_,_,p,.nil _,d⟩ : NativeGraphMixedShapeData31 _ _)=m :=
              Option.some.inj (by simpa only [hv,Option.map_some] using h)
            subst m
            exact congrArg (NativeHochShape31.cons p) (ih d hv)
      · intro q h
        change (nativeGraphMixedShapeView31 v).down.map (NativeHochShape31.cons p)=some q at h
        cases hv : (nativeGraphMixedShapeView31 v).down with
        | none => simp [hv] at h
        | some d =>
            have hd : NativeHochShape31.cons p d=q :=
              Option.some.inj (by simpa only [hv,Option.map_some] using h)
            subst q
            exact congrArg (NativeHochShape31.cons p) (ih d hv)

theorem nativeGraphMixedShapeView_read_sound31 {b : S}
    (s : NativeHochShape31 (S ⊕ T) (.inr c) (.inl b)) (m : NativeGraphMixedShapeData31 c b)
    (h : nativeGraphMixedShapeView31 s=some m) : s=nativeGraphMixedShapeOfData31 F m :=
  nativeGraphMixedShapeView_sound31 F s m h

#print axioms nativeGraphMixedShapeView_sound31
#print axioms nativeGraphMixedShapeView_read_sound31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
