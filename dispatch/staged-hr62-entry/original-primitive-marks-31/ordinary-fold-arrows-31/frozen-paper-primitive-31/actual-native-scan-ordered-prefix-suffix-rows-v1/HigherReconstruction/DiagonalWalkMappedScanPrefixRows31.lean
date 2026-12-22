import HigherReconstruction.DiagonalWalkMappedScanRows31

/-! Stop an original mapped scan after a prescribed native prefix,
but retain the original remaining suffix in every face. In
particular the last prefix following face still sees the first
suffix letter when present. The resulting rows are ordered. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z : S} {o : T} {r n : ℤ}

def NativeMappedScanFaceRows31.concat31 {A : Type v}
    (X Y : NativeMappedScanFaceRows31 A) : NativeMappedScanFaceRows31 A :=
  ⟨X.unaryRows++Y.unaryRows,X.binaryRows++Y.binaryRows,X.terminalRows++Y.terminalRows⟩

def NativeMappedScanFaceRows31.advance31 {A : Type v}
    (a : A) (b c : List A) (X : NativeMappedScanFaceRows31 A) : NativeMappedScanFaceRows31 A :=
  ⟨a::X.unaryRows,b++X.binaryRows,c++X.terminalRows⟩

theorem nativeMappedScanFaceRows_advance_concat31 {A : Type v}
    (a : A) (b c : List A) (X Y : NativeMappedScanFaceRows31 A) :
    NativeMappedScanFaceRows31.advance31 a b c (X.concat31 Y) =
      (NativeMappedScanFaceRows31.advance31 a b c X).concat31 Y := by
  cases X
  cases Y
  simp [NativeMappedScanFaceRows31.advance31,NativeMappedScanFaceRows31.concat31,List.append_assoc]

def nativeMappedWalkPrefixFaceRows31 (F : L.Embedding M) (f : TermsAt M r)
    (A : Table.Walk L y z) (U : Table.Walk L x y) (V : Table.Walk M (F.obj z) o)
    (h : V.deg+((A.append U).map F).deg+r+1=n) : NativeMappedScanFaceRows31 ((M.hom (F.obj x) o).X n) :=
  Table.Walk.rec (motive:=fun z A => ∀ V : Table.Walk M (F.obj z) o,
      V.deg+((A.append U).map F).deg+r+1=n → NativeMappedScanFaceRows31 ((M.hom (F.obj x) o).X n))
    (fun _ _ => ⟨[],[],[]⟩)
    (fun {y₀ z₀ p} a A ih V h =>
      let b := F.push y₀ z₀ p a
      let W := (A.append U).map F
      have hb : V.deg+(p-1+W.deg)+r+1=n := h
      let P := V.append (Table.Walk.cons (p:=p) b (Table.Walk.nil (L:=M) (F.obj y₀)))
      have hP : P.deg+W.deg+r+1=n := by
        dsimp only [P]
        rw [deg_append,deg_cons,deg_nil]
        omega
      let R := nativeFollowingFaceRows31 f V b W hb
      NativeMappedScanFaceRows31.advance31 (inside f V b W hb) R.1 R.2 (ih P hP))
    A V h

theorem nativeMappedWalkSuffixDegree31 (F : L.Embedding M) (A : Table.Walk L y z)
    (U : Table.Walk L x y) (V : Table.Walk M (F.obj z) o)
    (h : V.deg+((A.append U).map F).deg+r+1=n) :
    (V.append (A.map F)).deg+(U.map F).deg+r+1=n := by
  rw [map_append,deg_append] at h
  rw [deg_append]
  omega

#print axioms nativeMappedScanFaceRows_advance_concat31
#print axioms nativeMappedWalkPrefixFaceRows31
#print axioms nativeMappedWalkSuffixDegree31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
