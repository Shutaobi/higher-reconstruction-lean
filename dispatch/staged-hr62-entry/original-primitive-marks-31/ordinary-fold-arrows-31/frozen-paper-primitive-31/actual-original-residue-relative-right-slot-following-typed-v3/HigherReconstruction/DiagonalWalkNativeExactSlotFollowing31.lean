import HigherReconstruction.DiagonalWalkNativeExactSlot31

/-! A strictly nonterminal original slot has a next genuine
homogeneous letter in its own tail. This is constructor data,
not an inferred value or a comparison by length alone. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y : S} {U : Table.Walk L x y} {j : ℕ}

structure NativeHochWalkHead31 (W : Table.Walk L x y) where
  middle : S
  degree : ℤ
  letter : (L.hom middle y).X degree
  tailWord : Table.Walk L x middle
  readsWord : .cons letter tailWord = W

def nativeHochWalkHeadOfPositive31 (W : Table.Walk L x y)
    (h : 0<nativeHochWalkLength31 W) : NativeHochWalkHead31 W := by
  cases W with
  | nil =>
    have h₀ : 0<0 := h
    omega
  | @cons Y Z q a w => exact ⟨Y,q,a,w,rfl⟩

def NativeHochWalkSlot31.followingHead31 (s : NativeHochWalkSlot31 U j)
    (h : j+1<nativeHochWalkLength31 U) : NativeHochWalkHead31 s.tailWord :=
  nativeHochWalkHeadOfPositive31 (U:=s.tailWord) s.tailWord (by
    have he : j+1+nativeHochWalkLength31 s.tailWord=nativeHochWalkLength31 U :=
      s.tail_length31
    omega)

def NativeHochWalkHead31.map31 {W : Table.Walk L x y} (F : L.Embedding M)
    (h : NativeHochWalkHead31 W) : NativeHochWalkHead31 (W.map F) where
  middle := F.obj h.middle
  degree := h.degree
  letter := F.push h.middle y h.degree h.letter
  tailWord := h.tailWord.map F
  readsWord := by
    have he : (Table.Walk.cons h.letter h.tailWord).map F = W.map F :=
      congrArg (fun z : Table.Walk L x y => z.map F) h.readsWord
    rw [map_cons] at he
    exact he

#print axioms NativeHochWalkSlot31.followingHead31
#print axioms NativeHochWalkHead31.map31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
