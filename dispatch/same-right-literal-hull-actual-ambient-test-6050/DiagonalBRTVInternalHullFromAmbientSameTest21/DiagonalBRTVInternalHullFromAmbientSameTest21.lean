import HigherReconstruction.DiagonalBRTVAdmitHull

/-! The same ambient finite retract/cone construction can be read
inside the full Hull of another generator, if its base already lies
there. Each cone is read by restricting its original represented test. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Hull
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}

theorem ambient_member_trans21 {K G X : S}
    (hG : L.Hull K G) (hX : L.Hull G X) : L.Hull K X := by
  induction hX with
  | base => exact hG
  | summand e _ ih => exact .summand e ih
  | cone e _ _ ih jh => exact .cone e ih jh

theorem internal_of_ambient_sameTest21 {K : S} (G : Subtype (L.Hull K)) {X : S}
    (h : L.Hull G.val X) (hX : L.Hull K X) :
    (L.full (fun Y : Subtype (L.Hull K) => Y.val)).Hull G ⟨X,hX⟩ := by
  revert hX
  induction h with
  | base =>
    intro hG
    have e : (⟨G.val,hG⟩ : Subtype (L.Hull K)) = G := Subtype.ext rfl
    rw [e]
    exact .base
  | @summand X Y n e hY ih =>
    intro hX
    have hKY := ambient_member_trans21 G.property hY
    exact .summand (Y:=⟨Y,hKY⟩) (n:=n) e (ih hKY)
  | @cone X Y Z e hX hY ih jh =>
    intro hZ
    have hKX := ambient_member_trans21 G.property hX
    have hKY := ambient_member_trans21 G.property hY
    obtain ⟨c,hc⟩ := e
    refine .cone (X:=⟨X,hKX⟩) (Y:=⟨Y,hKY⟩) ?_ (ih hKX) (jh hKY)
    exact ⟨⟨c.f,c.i,c.h,c.dh⟩,fun t => hc t.val⟩

theorem full_generator_of_reverseAmbient21 {K : S} (G : Subtype (L.Hull K))
    (hK : L.Hull G.val K) (X : Subtype (L.Hull K)) :
    (L.full (fun Y : Subtype (L.Hull K) => Y.val)).Hull G X :=
  internal_of_ambient_sameTest21 G (ambient_member_trans21 hK X.property) X.property

#print axioms ambient_member_trans21
#print axioms internal_of_ambient_sameTest21
#print axioms full_generator_of_reverseAmbient21
end HigherReconstruction.PointRecovery.Morita.Table.Hull
end
