import HigherReconstruction.DiagonalWalkMappedScanSlotValue31
import HigherReconstruction.DiagonalWalkNativeConsSlots31

/-! The original recursive scan prefix and the prefix of the
canonical dependent slot agree at the two native cons branches.
This preserves the selected letter and tail, not only the index. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z₀ : S} {z : T} {p r n : ℤ}

private theorem nativeScanSlot_append_nilRight31 {A B : T} (V : Table.Walk M A B) :
    V.append (Table.Walk.nil (L:=M) A) = V := by
  induction V with
  | nil => rfl
  | cons a V ih => exact congrArg (fun w => Table.Walk.cons a w) ih

private theorem nativeScanSlot_append_assoc31 {A B C D : T}
    (V : Table.Walk M C D) (W : Table.Walk M B C) (U : Table.Walk M A B) :
    (V.append W).append U = V.append (W.append U) := by
  induction V with
  | nil => rfl
  | cons a V ih => exact congrArg (fun w => Table.Walk.cons a w) ih

theorem nativeMappedScanSlotValue_head31 (F : L.Embedding M) (f : TermsAt M r)
    (a : (L.hom y z₀).X p) (U : Table.Walk L x y) (V : Table.Walk M (F.obj z₀) z)
    (h : V.deg+((Table.Walk.cons a U).map F).deg+r+1=n) :
    nativeMappedScanSlotValue31 F f
        (nativeHochWalkSlotAt31 (.cons a U) (nativeHochWalkConsHeadIndex31 a U)) V h =
      nativeScanFaceValue31 f V (F.push y z₀ p a) (U.map F) h := by
  rw [nativeHochWalkSlotAt_cons_head31]
  exact nativeScanFaceValue_prefix_congr31 f (F.push y z₀ p a) (U.map F)
    (nativeScanSlot_append_nilRight31 V)

theorem nativeMappedScanSlotValue_tail31 (F : L.Embedding M) (f : TermsAt M r)
    (a : (L.hom y z₀).X p) (U : Table.Walk L x y) (V : Table.Walk M (F.obj z₀) z)
    (i : Fin (nativeHochWalkLength31 U)) (h : V.deg+((Table.Walk.cons a U).map F).deg+r+1=n)
    (h' : (V.append (.cons (F.push y z₀ p a) (Table.Walk.nil (L:=M) (F.obj y)))).deg+
        (U.map F).deg+r+1=n) :
    nativeMappedScanSlotValue31 F f
        (nativeHochWalkSlotAt31 (.cons a U) (nativeHochWalkConsTailIndex31 a U i)) V h =
      nativeMappedScanSlotValue31 F f (nativeHochWalkSlotAt31 U i)
        (V.append (.cons (F.push y z₀ p a) (Table.Walk.nil (L:=M) (F.obj y)))) h' := by
  rw [nativeHochWalkSlotAt_cons_tail31]
  let s := nativeHochWalkSlotAt31 U i
  exact nativeScanFaceValue_prefix_congr31 f (F.push s.sourceLabel s.targetLabel s.degree s.letter)
    (s.tailWord.map F) (nativeScanSlot_append_assoc31 V
      (.cons (F.push y z₀ p a) (Table.Walk.nil (L:=M) (F.obj y))) (s.headWord.map F)).symm

#print axioms nativeMappedScanSlotValue_head31
#print axioms nativeMappedScanSlotValue_tail31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
