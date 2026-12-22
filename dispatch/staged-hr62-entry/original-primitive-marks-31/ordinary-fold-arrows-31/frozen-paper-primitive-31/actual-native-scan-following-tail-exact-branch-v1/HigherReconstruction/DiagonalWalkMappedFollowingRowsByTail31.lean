import HigherReconstruction.DiagonalWalkMappedFollowingRows31
import HigherReconstruction.DiagonalWalkNativeHochArityGauge31
import HigherReconstruction.DiagonalWalkFinalFaceSignedPrefix31

/-! At an actual selected slot the length of its very same native
tail decides which following row is present. In the empty case
the two literal terminal faces reduce to the checked signed
final-face comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p r s n : ℤ}

theorem nativeFollowingFaceRows_empty31 (f : TermsAt L r) (V : Table.Walk L y z)
    (a : (L.hom d y).X p) (U : Table.Walk L x d)
    (h : V.deg+(p-1+U.deg)+r+1=n) (hU : nativeHochWalkLength31 U=0) :
    (nativeFollowingFaceRows31 f V a U h).1.sum=0 ∧
      (nativeFollowingFaceRows31 f V a U h).2.sum=following f V a U h := by
  cases U with
  | nil =>
    change ([] : List ((L.hom x z).X n)).sum=0 ∧
      [finalFace f V a h].sum=finalFace f V a h
    simp
  | cons b U =>
    have he := nativeHochWalkLength_cons31 b U
    omega

theorem nativeFollowingFaceRows_nonempty31 (f : TermsAt L r) (V : Table.Walk L y z)
    (a : (L.hom d y).X p) (U : Table.Walk L x d)
    (h : V.deg+(p-1+U.deg)+r+1=n) (hU : 0<nativeHochWalkLength31 U) :
    (nativeFollowingFaceRows31 f V a U h).1.sum=following f V a U h ∧
      (nativeFollowingFaceRows31 f V a U h).2.sum=0 := by
  cases U with
  | nil =>
    have he : 0<0 := hU
    omega
  | cons b U =>
    change [collapse f V a b U h].sum=collapse f V a b U h ∧
      ([] : List ((L.hom x z).X n)).sum=0
    simp

theorem following_signedPrefix_cancel_of_empty31 (f : TermsAt L r) (g : TermsAt L s)
    (V W : Table.Walk L y z) (a : (L.hom d y).X p) (U : Table.Walk L x d) (t : ℤ)
    (hU : nativeHochWalkLength31 U=0) (e : V.deg+s=W.deg+r)
    (hread : g V e=twist t (f W rfl)) (h : V.deg+(p-1+U.deg)+s+1=n) :
    following (p:=p) (n:=n) g V a U h +
      twist (t+1) (following (p:=p) (n:=n) f W a U (by omega)) = 0 := by
  cases U with
  | nil => exact finalFace_signedPrefix_cancel31 f g V W a t e hread h
  | cons b U =>
    have hb := nativeHochWalkLength_cons31 b U
    omega

#print axioms nativeFollowingFaceRows_empty31
#print axioms nativeFollowingFaceRows_nonempty31
#print axioms following_signedPrefix_cancel_of_empty31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
