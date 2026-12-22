import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! Read the original signed differential of the literal cone on the
native cone's actual second projection; the triple is not a new model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

abbrev ActualNativeChainConeSourceDoubleTerm31 (A B : BoundedCoh R) (i : ℤ) :=
  A.cochain.X (i+1) × (B.cochain.X (i+1) × A.cochain.X (i+1+1))

abbrev actualNativeChainConeSourceDouble31 {A B : BoundedCoh R} (f : A ⟶ B) :
    BoundedCoh R :=
  chainCone31 (actualNativeChainConeSourceProjection31 f)

theorem actualNativeChainConeSourceDouble_d31 {A B : BoundedCoh R}
    (f : A ⟶ B) (i : ℤ) (a : A.cochain.X (i+1)) (b : B.cochain.X (i+1))
    (c : A.cochain.X (i+1+1)) :
    (actualNativeChainConeSourceDouble31 f).cochain.d i (a,(b,c)) =
      (-A.cochain.d (i+1) a + c,
        (-(B.cochain.d (i+1) b + (show Chain A.cochain B.cochain from f).app (i+1+1) c),
          A.cochain.d (i+1+1) c)) := by
  let F : Chain A.cochain B.cochain := f
  change (@Add.add (A.cochain.X (i+1+1)) _ ((nativeShift31 A 1).cochain.d i a) c,
      (-(B.cochain.d (i+1) b + F.app (i+1+1) c), -(-A.cochain.d (i+1+1) c))) = _
  rw [actualNativeShiftOneSigned_d31, neg_neg]
  rfl

#print axioms actualNativeChainConeSourceDouble_d31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
