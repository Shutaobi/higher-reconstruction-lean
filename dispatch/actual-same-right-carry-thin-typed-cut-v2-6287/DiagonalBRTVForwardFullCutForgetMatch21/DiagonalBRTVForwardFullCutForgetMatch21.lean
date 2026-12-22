import HigherReconstruction.DiagonalBRTVSlice

/-! Forgetting a full target cut of one literal forward arrow keeps
the actual closed maps and their original degree-zero inverse laws.
Elaborate these fields with abstract Hom carriers, not concrete
matrix labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.QuasiEquivalence
universe u v w
variable {k : Type u} [Field k] {C D : Category.{u,v,w} k}
variable {P : D.Obj → Prop}

def fullTargetCutForgetMatch21 (q : QuasiEquivalence C (Slice.cut D P))
    {X : C.Obj} {Y : Subtype P}
    (m : (Slice.cut D P).dg.Match (q.obj X) Y) :
    D.dg.Match (q.obj X).val Y.val :=
  ⟨m.f,m.g,m.gf,m.fg⟩

theorem forwardCarryForgetFullTargetCut21 (q : QuasiEquivalence C (Slice.cut D P))
    {X : C.Obj} {Y : Subtype P} (h : (Route.forward q).carries X Y) :
    Nonempty (D.dg.Match (q.obj X).val Y.val) := by
  obtain ⟨m⟩ := h
  exact ⟨fullTargetCutForgetMatch21 q m⟩

#print axioms fullTargetCutForgetMatch21
#print axioms forwardCarryForgetFullTargetCut21
end HigherReconstruction.PointRecovery.Morita.QuasiEquivalence
end
