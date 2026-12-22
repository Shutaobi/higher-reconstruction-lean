import HigherReconstruction.DiagonalWalkMappedScanRowsAppendSplit31
import HigherReconstruction.DiagonalWalkMappedScanRowsScalarCanonicalSum31

/-! The ordered original rows of a native right word do not change
when its literal image is scanned using the identity embedding.
The proof aligns the actual pushed letter, retained tail, and
advanced prefix at every constructor; no sign is added. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z : S} {a₀ b₀ c₀ o : T} {p r n : ℤ}

private theorem nativeMappedScanRows_inside_tail_congr31
    (f : TermsAt M r) (V : Table.Walk M b₀ o) (a : (M.hom a₀ b₀).X p)
    {U W : Table.Walk M c₀ a₀}
    {hU : V.deg+(p-1+U.deg)+r+1=n} {hW : V.deg+(p-1+W.deg)+r+1=n} (e : U=W) :
    inside f V a U hU = inside f V a W hW := by
  subst W
  rfl

private theorem nativeMappedScanRows_following_tail_congr31
    (f : TermsAt M r) (V : Table.Walk M b₀ o) (a : (M.hom a₀ b₀).X p)
    {U W : Table.Walk M c₀ a₀}
    {hU : V.deg+(p-1+U.deg)+r+1=n} {hW : V.deg+(p-1+W.deg)+r+1=n} (e : U=W) :
    nativeFollowingFaceRows31 f V a U hU = nativeFollowingFaceRows31 f V a W hW := by
  subst W
  rfl

theorem nativeMappedWalkFaceRows_ofLiteralImage31 (F : L.Embedding M) (f : TermsAt M r)
    (U : Table.Walk L x y) (V : Table.Walk M (F.obj y) o)
    (hF : V.deg+(U.map F).deg+r+1=n)
    (hI : V.deg+((U.map F).map (nativeWalkLiteralEmbedding31 M)).deg+r+1=n) :
    nativeMappedWalkFaceRows31 (nativeWalkLiteralEmbedding31 M) f (U.map F) V hI =
      nativeMappedWalkFaceRows31 F f U V hF := by
  revert V hF hI
  induction U with
  | nil =>
    intro V hF hI
    rfl
  | @cons y₀ z₀ q a U ih =>
    intro V hF hI
    let b := F.push y₀ z₀ q a
    let W := U.map F
    let I := nativeWalkLiteralEmbedding31 M
    let W' := W.map I
    let P := V.append (Table.Walk.cons (p:=q) b (Table.Walk.nil (L:=M) (F.obj y₀)))
    have e : W'=W := nativeWalkLiteralEmbedding_map31 W
    have h₀ : V.deg+(q-1+W.deg)+r+1=n := hF
    have h₁ : V.deg+(q-1+W'.deg)+r+1=n := hI
    have hP : P.deg+W.deg+r+1=n := by
      dsimp only [P]
      rw [deg_append,deg_cons,deg_nil]
      omega
    have hP' : P.deg+W'.deg+r+1=n := by rw [e]; exact hP
    let RF := nativeFollowingFaceRows31 f V b W h₀
    let RI := nativeFollowingFaceRows31 f V b W' h₁
    have hInside : inside f V b W' h₁=inside f V b W h₀ :=
      nativeMappedScanRows_inside_tail_congr31 f V b e
    have hFollowing : RI=RF := nativeMappedScanRows_following_tail_congr31 f V b e
    have hTail : nativeMappedWalkFaceRows31 I f W P hP' =
        nativeMappedWalkFaceRows31 F f U P hP := ih P hP hP'
    change NativeMappedScanFaceRows31.advance31 (inside f V b W' h₁) RI.1 RI.2
        (nativeMappedWalkFaceRows31 I f W P hP') =
      NativeMappedScanFaceRows31.advance31 (inside f V b W h₀) RF.1 RF.2
        (nativeMappedWalkFaceRows31 F f U P hP)
    rw [hInside,hFollowing,hTail]

#print axioms nativeMappedWalkFaceRows_ofLiteralImage31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
