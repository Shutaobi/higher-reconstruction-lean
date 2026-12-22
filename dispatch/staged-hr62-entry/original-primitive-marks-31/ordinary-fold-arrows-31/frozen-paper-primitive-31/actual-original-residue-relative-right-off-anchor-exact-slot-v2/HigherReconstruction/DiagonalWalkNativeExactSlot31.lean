import HigherReconstruction.DiagonalWalkNativeHochArityGauge31

/-! A position in a native Walk selects one actual homogeneous
letter, with its true adjacent labels and the exact prefix and
suffix equation. Only the original constructors are used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y : S}

structure NativeHochWalkSlot31 (U : Table.Walk L x y) (j : ℕ) where
  sourceLabel : S
  targetLabel : S
  degree : ℤ
  headWord : Table.Walk L targetLabel y
  letter : (L.hom sourceLabel targetLabel).X degree
  tailWord : Table.Walk L x sourceLabel
  readsWord : headWord.append (.cons letter tailWord) = U
  prefixLength : nativeHochWalkLength31 headWord = j

def nativeHochWalkSlotAt31 (U : Table.Walk L x y) (i : Fin (nativeHochWalkLength31 U)) :
    NativeHochWalkSlot31 U i.val := by
  revert i
  induction U with
  | nil =>
    intro i
    exact Fin.elim0 (show Fin 0 from i)
  | @cons Y Z p a W ih =>
    intro i
    by_cases hi : i.val=0
    · refine ⟨Y,Z,p,Table.Walk.nil (L:=L) Z,a,W,rfl,?_⟩
      exact (nativeHochWalkLength_nil31 Z).trans hi.symm
    · have hlen := nativeHochWalkLength_cons31 a W
      have hib : i.val<nativeHochWalkLength31 W+1 :=
        (congrArg (fun t : ℕ => i.val<t) hlen).mp i.isLt
      let i₀ : Fin (nativeHochWalkLength31 W) := ⟨i.val-1,by omega⟩
      let A := ih i₀
      refine ⟨A.sourceLabel,A.targetLabel,A.degree,.cons a A.headWord,A.letter,A.tailWord,?_,?_⟩
      · exact congrArg (fun w => Table.Walk.cons a w) A.readsWord
      · calc
          nativeHochWalkLength31 (.cons a A.headWord) =
              nativeHochWalkLength31 A.headWord+1 :=
            nativeHochWalkLength_cons31 a A.headWord
          _ = i₀.val+1 := congrArg (·+1) A.prefixLength
          _ = i.val := by
            change i.val-1+1=i.val
            omega

theorem NativeHochWalkSlot31.tail_length31 {U : Table.Walk L x y} {j : ℕ}
    (s : NativeHochWalkSlot31 U j) :
    j+1+nativeHochWalkLength31 s.tailWord=nativeHochWalkLength31 U := by
  calc
    j+1+nativeHochWalkLength31 s.tailWord = j+(nativeHochWalkLength31 s.tailWord+1) := by omega
    _ = nativeHochWalkLength31 s.headWord+(nativeHochWalkLength31 s.tailWord+1) :=
      congrArg (fun t : ℕ => t+(nativeHochWalkLength31 s.tailWord+1)) s.prefixLength.symm
    _ = nativeHochWalkLength31 s.headWord+nativeHochWalkLength31 (.cons s.letter s.tailWord) :=
      congrArg (fun t : ℕ => nativeHochWalkLength31 s.headWord+t)
        (nativeHochWalkLength_cons31 s.letter s.tailWord).symm
    _ = nativeHochWalkLength31 (s.headWord.append (.cons s.letter s.tailWord)) :=
      (nativeHochWalkLength_append31 s.headWord (.cons s.letter s.tailWord)).symm
    _ = nativeHochWalkLength31 U :=
      congrArg (fun a : Table.Walk L x y => nativeHochWalkLength31 a) s.readsWord

#print axioms nativeHochWalkSlotAt31
#print axioms NativeHochWalkSlot31.tail_length31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
