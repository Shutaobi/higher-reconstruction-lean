import HigherReconstruction.DiagonalWalkMappedScanPrefixRows31

/-! Split the original rows as ordered list concatenations. The
first part stops on the same prefix constructor; the suffix part
is exactly the original continuation of that scan. No twist,
reversal, term cancellation or duplicate row is introduced. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z : S} {o : T} {r n : ℤ}

private theorem nativeMappedPrefixRows_append_nilRight31 {B C : T} (V : Table.Walk M B C) :
    V.append (Table.Walk.nil (L:=M) B) = V := by
  induction V with
  | nil => rfl
  | cons a V ih => exact congrArg (fun w => Table.Walk.cons a w) ih

private theorem nativeMappedPrefixRows_append_assoc31 {A B C D : T}
    (V : Table.Walk M C D) (W : Table.Walk M B C) (U : Table.Walk M A B) :
    (V.append W).append U = V.append (W.append U) := by
  induction V with
  | nil => rfl
  | cons a V ih => exact congrArg (fun w => Table.Walk.cons a w) ih

theorem nativeMappedWalkFaceRows_prefix_congr31 (F : L.Embedding M) (f : TermsAt M r)
    (U : Table.Walk L x y) {V W : Table.Walk M (F.obj y) o}
    {hV : V.deg+(U.map F).deg+r+1=n} {hW : W.deg+(U.map F).deg+r+1=n} (e : V=W) :
    nativeMappedWalkFaceRows31 F f U V hV = nativeMappedWalkFaceRows31 F f U W hW := by
  subst W
  rfl

theorem nativeMappedWalkFaceRows_append31 (F : L.Embedding M) (f : TermsAt M r)
    (A : Table.Walk L y z) (U : Table.Walk L x y) (V : Table.Walk M (F.obj z) o)
    (h : V.deg+((A.append U).map F).deg+r+1=n) :
    nativeMappedWalkFaceRows31 F f (A.append U) V h =
      (nativeMappedWalkPrefixFaceRows31 F f A U V h).concat31
        (nativeMappedWalkFaceRows31 F f U (V.append (A.map F))
          (nativeMappedWalkSuffixDegree31 F A U V h)) := by
  revert V h
  induction A with
  | nil =>
    intro V h
    exact nativeMappedWalkFaceRows_prefix_congr31 F f U (nativeMappedPrefixRows_append_nilRight31 V).symm
  | @cons y₀ z₀ p a A ih =>
    intro V h
    let b := F.push y₀ z₀ p a
    let W := (A.append U).map F
    have hb : V.deg+(p-1+W.deg)+r+1=n := h
    let P := V.append (Table.Walk.cons (p:=p) b (Table.Walk.nil (L:=M) (F.obj y₀)))
    have hP : P.deg+W.deg+r+1=n := by
      dsimp only [P]
      rw [deg_append,deg_cons,deg_nil]
      omega
    let R := nativeFollowingFaceRows31 f V b W hb
    let Q := nativeMappedWalkPrefixFaceRows31 F f A U P hP
    let E := nativeMappedWalkFaceRows31 F f U (P.append (A.map F))
      (nativeMappedWalkSuffixDegree31 F A U P hP)
    let E' := nativeMappedWalkFaceRows31 F f U (V.append ((Table.Walk.cons a A).map F))
      (nativeMappedWalkSuffixDegree31 F (.cons a A) U V h)
    have hE : E=E' :=
      nativeMappedWalkFaceRows_prefix_congr31 F f U (nativeMappedPrefixRows_append_assoc31 V
        (.cons b (Table.Walk.nil (L:=M) (F.obj y₀))) (A.map F))
    have hQ : nativeMappedWalkFaceRows31 F f (A.append U) P hP = Q.concat31 E := ih P hP
    change NativeMappedScanFaceRows31.advance31 (inside f V b W hb) R.1 R.2
        (nativeMappedWalkFaceRows31 F f (A.append U) P hP) =
      (NativeMappedScanFaceRows31.advance31 (inside f V b W hb) R.1 R.2 Q).concat31 E'
    rw [hQ,hE]
    exact nativeMappedScanFaceRows_advance_concat31 _ _ _ _ _

#print axioms nativeMappedWalkFaceRows_append31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
