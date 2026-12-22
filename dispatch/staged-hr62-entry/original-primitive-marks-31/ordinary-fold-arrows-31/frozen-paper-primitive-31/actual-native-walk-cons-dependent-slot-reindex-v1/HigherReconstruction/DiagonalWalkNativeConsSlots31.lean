import HigherReconstruction.DiagonalWalkNativeConsPositions31
import HigherReconstruction.DiagonalWalkNativeExactSlot31

/-! The actual slot selected at every cons-word position follows
the original constructors. The first selects the original head,
and a successor selects the same native tail slot after prepending
the one original arrow. Both equations preserve the dependent
labels, degree, suffix, and exact join. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z : S} {p : ℤ}

def nativeHochWalkConsHeadSlot31 (a : (L.hom y z).X p) (U : Table.Walk L x y) :
    NativeHochWalkSlot31 (.cons a U) 0 :=
  ⟨y,z,p,Table.Walk.nil (L:=L) z,a,U,rfl,nativeHochWalkLength_nil31 z⟩

def NativeHochWalkSlot31.consPrefix31 {U : Table.Walk L x y} {j : ℕ}
    (a : (L.hom y z).X p) (s : NativeHochWalkSlot31 U j) :
    NativeHochWalkSlot31 (.cons a U) (j+1) where
  sourceLabel := s.sourceLabel
  targetLabel := s.targetLabel
  degree := s.degree
  headWord := .cons a s.headWord
  letter := s.letter
  tailWord := s.tailWord
  readsWord := congrArg (fun w => Table.Walk.cons a w) s.readsWord
  prefixLength := (nativeHochWalkLength_cons31 a s.headWord).trans
    (congrArg (·+1) s.prefixLength)

theorem nativeHochWalkSlotAt_cons_head31 (a : (L.hom y z).X p) (U : Table.Walk L x y) :
    nativeHochWalkSlotAt31 (.cons a U) (nativeHochWalkConsHeadIndex31 a U) =
      nativeHochWalkConsHeadSlot31 a U := by
  simp [nativeHochWalkSlotAt31,nativeHochWalkConsHeadIndex31,nativeHochWalkConsHeadSlot31]

theorem nativeHochWalkSlotAt_cons_tail31 (a : (L.hom y z).X p) (U : Table.Walk L x y)
    (i : Fin (nativeHochWalkLength31 U)) :
    nativeHochWalkSlotAt31 (.cons a U) (nativeHochWalkConsTailIndex31 a U i) =
      NativeHochWalkSlot31.consPrefix31 a (nativeHochWalkSlotAt31 U i) := by
  cases i with
  | mk j hj =>
    simp [nativeHochWalkSlotAt31,nativeHochWalkConsTailIndex31,NativeHochWalkSlot31.consPrefix31]

theorem nativeHochWalkConsSlot_reindex31 (a : (L.hom y z).X p) (U : Table.Walk L x y)
    (i : Option (Fin (nativeHochWalkLength31 U))) :
    nativeHochWalkSlotAt31 (.cons a U) ((nativeHochWalkConsIndexEquiv31 a U) i) =
      (match i with
       | none => nativeHochWalkConsHeadSlot31 a U
       | some j => NativeHochWalkSlot31.consPrefix31 a (nativeHochWalkSlotAt31 U j)) := by
  cases i with
  | none => exact nativeHochWalkSlotAt_cons_head31 a U
  | some j => exact nativeHochWalkSlotAt_cons_tail31 a U j

#print axioms nativeHochWalkSlotAt_cons_head31
#print axioms nativeHochWalkSlotAt_cons_tail31
#print axioms nativeHochWalkConsSlot_reindex31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
