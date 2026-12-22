import HigherReconstruction.DiagonalWalkNativeExactSlot31

/-! A cut retains the two original dependent subwords and
their genuine append equality. Every nonterminal cut is
read from the already checked canonical native slot. Only
the final cut additionally has an empty remaining word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y : S}

structure NativeHochWalkCut31 (W : Table.Walk L x y) (j : ℕ) where
  label : S
  prefixWord : Table.Walk L label y
  remainder : Table.Walk L x label
  readsWord : prefixWord.append remainder = W
  prefixLength : nativeHochWalkLength31 prefixWord = j

private theorem nativeWalkFinalCut_append31 (W : Table.Walk L x y) :
    W.append (Table.Walk.nil x) = W := by
  induction W with
  | nil => rfl
  | @cons a b p f U ih =>
    exact congrArg (fun v : Table.Walk L x a => Table.Walk.cons (p:=p) f v) ih

def NativeHochWalkSlot31.beforeCut31 {W : Table.Walk L x y} {j : ℕ}
    (s : NativeHochWalkSlot31 W j) : NativeHochWalkCut31 W j where
  label := s.targetLabel
  prefixWord := s.headWord
  remainder := Table.Walk.cons (p:=s.degree) s.letter s.tailWord
  readsWord := s.readsWord
  prefixLength := s.prefixLength

def nativeHochWalkCutAt31 (W : Table.Walk L x y)
    (i : Fin (nativeHochWalkLength31 W+1)) : NativeHochWalkCut31 W i.val := by
  by_cases h : i.val<nativeHochWalkLength31 W
  · exact (nativeHochWalkSlotAt31 W ⟨i.val,h⟩).beforeCut31
  · have e : nativeHochWalkLength31 W=i.val := by have hi := i.isLt; omega
    exact ⟨x,W,Table.Walk.nil x,nativeWalkFinalCut_append31 W,e⟩

theorem NativeHochWalkCut31.deg_add31 {W : Table.Walk L x y} {j : ℕ}
    (c : NativeHochWalkCut31 W j) : c.prefixWord.deg + c.remainder.deg = W.deg :=
  (deg_append c.prefixWord c.remainder).symm.trans
    (congrArg (fun w : Table.Walk L x y => w.deg) c.readsWord)

theorem NativeHochWalkCut31.length_add31 {W : Table.Walk L x y} {j : ℕ}
    (c : NativeHochWalkCut31 W j) :
    j + nativeHochWalkLength31 c.remainder = nativeHochWalkLength31 W := by
  calc
    j+nativeHochWalkLength31 c.remainder =
      nativeHochWalkLength31 c.prefixWord + nativeHochWalkLength31 c.remainder :=
      congrArg (·+nativeHochWalkLength31 c.remainder) c.prefixLength.symm
    _ = nativeHochWalkLength31 (c.prefixWord.append c.remainder) :=
      (nativeHochWalkLength_append31 c.prefixWord c.remainder).symm
    _ = nativeHochWalkLength31 W := congrArg (fun V : Table.Walk L x y => nativeHochWalkLength31 V) c.readsWord

#print axioms nativeHochWalkCutAt31
#print axioms NativeHochWalkCut31.deg_add31
#print axioms NativeHochWalkCut31.length_add31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
