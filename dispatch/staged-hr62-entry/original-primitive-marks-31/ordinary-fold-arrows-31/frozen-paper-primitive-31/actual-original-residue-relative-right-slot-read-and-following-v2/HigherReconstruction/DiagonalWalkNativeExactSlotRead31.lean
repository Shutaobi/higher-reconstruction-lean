import HigherReconstruction.DiagonalWalkNativeExactSlot31

/-! Map the exact selected native slot, or prepend an actual Walk
without reselecting any letter. The rejoined source word agrees
literally under the frozen Walk operations. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z b : S} {U : Table.Walk L x y} {j : ℕ}

private theorem nativeHochWalkSlot_append_assoc31
    (A : Table.Walk L z b) (B : Table.Walk L y z) (C : Table.Walk L x y) :
    (A.append B).append C = A.append (B.append C) := by
  induction A with
  | nil => rfl
  | cons a A ih => exact congrArg (fun w => Table.Walk.cons a w) ih

def NativeHochWalkSlot31.map31 (F : L.Embedding M) (s : NativeHochWalkSlot31 U j) :
    NativeHochWalkSlot31 (U.map F) j where
  sourceLabel := F.obj s.sourceLabel
  targetLabel := F.obj s.targetLabel
  degree := s.degree
  headWord := s.headWord.map F
  letter := F.push s.sourceLabel s.targetLabel s.degree s.letter
  tailWord := s.tailWord.map F
  readsWord := by
    have h : (s.headWord.append (Table.Walk.cons s.letter s.tailWord)).map F = U.map F :=
      congrArg (fun w : Table.Walk L x y => w.map F) s.readsWord
    rw [map_append,map_cons] at h
    exact h
  prefixLength := (nativeHochWalkLength_map31 F s.headWord).trans s.prefixLength

def NativeHochWalkSlot31.prepend31 (V : Table.Walk L y z) (s : NativeHochWalkSlot31 U j) :
    NativeHochWalkSlot31 (V.append U) (nativeHochWalkLength31 V+j) where
  sourceLabel := s.sourceLabel
  targetLabel := s.targetLabel
  degree := s.degree
  headWord := V.append s.headWord
  letter := s.letter
  tailWord := s.tailWord
  readsWord := (nativeHochWalkSlot_append_assoc31 V s.headWord (.cons s.letter s.tailWord)).trans
    (congrArg (fun w : Table.Walk L x y => V.append w) s.readsWord)
  prefixLength := (nativeHochWalkLength_append31 V s.headWord).trans
    (congrArg (fun i : ℕ => nativeHochWalkLength31 V+i) s.prefixLength)

#print axioms NativeHochWalkSlot31.map31
#print axioms NativeHochWalkSlot31.prepend31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
