import HigherReconstruction.DiagonalWalkRecursion

/-! The two actual alternatives at the slot following a unary
face. A nil tail emits only the true terminal face; a cons tail
emits only its actual adjacent binary collapse. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p r n : ℤ}

def nativeFollowingFaceRows31 (f : TermsAt L r) (V : Table.Walk L y z)
    (a : (L.hom d y).X p) (U : Table.Walk L x d)
    (h : V.deg+(p-1+U.deg)+r+1=n) :
    List ((L.hom x z).X n) × List ((L.hom x z).X n) :=
  Table.Walk.rec (motive:=fun d U => ∀ a : (L.hom d y).X p,
      V.deg+(p-1+U.deg)+r+1=n → List ((L.hom x z).X n) × List ((L.hom x z).X n))
    (fun a h => ([],[finalFace f V a h]))
    (fun b U _ a h => ([collapse f V a b U h],[])) U a h

theorem following_eq_nativeFaceRows31 (f : TermsAt L r) (V : Table.Walk L y z)
    (a : (L.hom d y).X p) (U : Table.Walk L x d)
    (h : V.deg+(p-1+U.deg)+r+1=n) :
    following (n:=n) f V a U h =
      (nativeFollowingFaceRows31 f V a U h).1.sum+(nativeFollowingFaceRows31 f V a U h).2.sum := by
  cases U with
  | nil =>
    change finalFace f V a h = ([] : List ((L.hom x z).X n)).sum + [finalFace f V a h].sum
    simp
  | cons b U =>
    change collapse f V a b U h = [collapse f V a b U h].sum + [].sum
    simp

#print axioms nativeFollowingFaceRows31
#print axioms following_eq_nativeFaceRows31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
