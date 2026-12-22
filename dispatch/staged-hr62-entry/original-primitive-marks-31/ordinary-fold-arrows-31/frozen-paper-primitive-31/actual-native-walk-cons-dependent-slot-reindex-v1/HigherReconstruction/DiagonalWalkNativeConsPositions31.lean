import HigherReconstruction.DiagonalWalkNativeHochArityGauge31

/-! Original positions of a native cons-word: one head position
and one position for each actual position in its original tail.
Bounds use the certified length of the same constructor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z : S} {p : ℤ}

def nativeHochWalkConsHeadIndex31 (a : (L.hom y z).X p) (U : Table.Walk L x y) :
    Fin (nativeHochWalkLength31 (.cons a U)) :=
  ⟨0,(congrArg (fun n : ℕ => 0<n) (nativeHochWalkLength_cons31 a U)).mpr
    (Nat.succ_pos (nativeHochWalkLength31 U))⟩

def nativeHochWalkConsTailIndex31 (a : (L.hom y z).X p) (U : Table.Walk L x y)
    (i : Fin (nativeHochWalkLength31 U)) : Fin (nativeHochWalkLength31 (.cons a U)) := by
  refine ⟨i.val+1,?_⟩
  apply (congrArg (fun n : ℕ => i.val+1<n) (nativeHochWalkLength_cons31 a U)).mpr
  have hi := i.isLt
  omega

def nativeHochWalkConsIndexEquiv31 (a : (L.hom y z).X p) (U : Table.Walk L x y) :
    Option (Fin (nativeHochWalkLength31 U)) ≃ Fin (nativeHochWalkLength31 (.cons a U)) where
  toFun
    | none => nativeHochWalkConsHeadIndex31 a U
    | some i => nativeHochWalkConsTailIndex31 a U i
  invFun i :=
    if hi : i.val=0 then none else some ⟨i.val-1,by
      have hb : i.val < nativeHochWalkLength31 U+1 :=
        (congrArg (fun n : ℕ => i.val<n) (nativeHochWalkLength_cons31 a U)).mp i.isLt
      omega⟩
  left_inv := by
    intro t
    cases t with
    | none => simp [nativeHochWalkConsHeadIndex31]
    | some i =>
      cases i with
      | mk j hj => simp [nativeHochWalkConsTailIndex31]
  right_inv i := by
    by_cases hi : i.val=0
    · simp only [dif_pos hi]
      exact Fin.ext hi.symm
    · simp only [dif_neg hi]
      apply Fin.ext
      change i.val-1+1=i.val
      omega

#print axioms nativeHochWalkConsIndexEquiv31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
