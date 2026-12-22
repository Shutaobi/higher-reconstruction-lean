import HigherReconstruction.DiagonalWalkMappedFollowingRows31

/-! Partition the actual recursive suffix scan of a mapped native
word. This recursion advances on the original source Walk and
stores its true unary, adjacent binary, and terminal faces
separately. There is no outside front or output differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y : S} {z : T} {r n : ℤ}

structure NativeMappedScanFaceRows31 (A : Type v) where
  unaryRows : List A
  binaryRows : List A
  terminalRows : List A

def nativeMappedWalkFaceRows31 (F : L.Embedding M) (f : TermsAt M r)
    (U : Table.Walk L x y) (V : Table.Walk M (F.obj y) z)
    (h : V.deg+(U.map F).deg+r+1=n) : NativeMappedScanFaceRows31 ((M.hom (F.obj x) z).X n) :=
  Table.Walk.rec (motive:=fun y U => ∀ V : Table.Walk M (F.obj y) z,
      V.deg+(U.map F).deg+r+1=n → NativeMappedScanFaceRows31 ((M.hom (F.obj x) z).X n))
    (fun _ _ => ⟨[],[],[]⟩)
    (fun {y₀ z₀ p} a U ih V h =>
      let b := F.push y₀ z₀ p a
      let W := U.map F
      have hb : V.deg+(p-1+W.deg)+r+1=n := h
      let P := V.append (Table.Walk.cons (p:=p) b (Table.Walk.nil (L:=M) (F.obj y₀)))
      have hP : P.deg+W.deg+r+1=n := by
        dsimp only [P]
        rw [deg_append,deg_cons,deg_nil]
        omega
      let R := nativeFollowingFaceRows31 f V b W hb
      let Q := ih P hP
      ⟨inside f V b W hb :: Q.unaryRows,R.1++Q.binaryRows,R.2++Q.terminalRows⟩)
    U V h

theorem scan_eq_nativeMappedFaceRows31 (F : L.Embedding M) (f : TermsAt M r)
    (U : Table.Walk L x y) (V : Table.Walk M (F.obj y) z)
    (h : V.deg+(U.map F).deg+r+1=n) :
    scan f V (U.map F) h =
      (nativeMappedWalkFaceRows31 F f U V h).unaryRows.sum +
        (nativeMappedWalkFaceRows31 F f U V h).binaryRows.sum +
        (nativeMappedWalkFaceRows31 F f U V h).terminalRows.sum := by
  revert V h
  induction U with
  | nil =>
    intro V h
    change scan f V (Table.Walk.nil (L:=M) (F.obj x)) h =
      ([] : List ((M.hom (F.obj x) z).X n)).sum + [].sum + [].sum
    simp only [scan_nil,List.sum_nil,add_zero]
  | @cons y₀ z₀ p a U ih =>
    intro V h
    let b := F.push y₀ z₀ p a
    let W := U.map F
    have hb : V.deg+(p-1+W.deg)+r+1=n := h
    let P := V.append (Table.Walk.cons (p:=p) b (Table.Walk.nil (L:=M) (F.obj y₀)))
    have hP : P.deg+W.deg+r+1=n := by
      dsimp only [P]
      rw [deg_append,deg_cons,deg_nil]
      omega
    let R := nativeFollowingFaceRows31 f V b W hb
    let Q := nativeMappedWalkFaceRows31 F f U P hP
    have hScan : scan f V (.cons b W) hb =
        inside f V b W hb + following f V b W hb + scan f P W hP :=
      scan_cons f V b W hb
    have hR : following f V b W hb = R.1.sum+R.2.sum :=
      following_eq_nativeFaceRows31 f V b W hb
    have hQ : scan f P W hP = Q.unaryRows.sum+Q.binaryRows.sum+Q.terminalRows.sum :=
      ih P hP
    change scan f V (.cons b W) hb =
      (inside f V b W hb :: Q.unaryRows).sum +
        (R.1++Q.binaryRows).sum + (R.2++Q.terminalRows).sum
    rw [hScan,hR,hQ]
    simp only [List.sum_cons,List.sum_append]
    abel

#print axioms nativeMappedWalkFaceRows31
#print axioms scan_eq_nativeMappedFaceRows31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
