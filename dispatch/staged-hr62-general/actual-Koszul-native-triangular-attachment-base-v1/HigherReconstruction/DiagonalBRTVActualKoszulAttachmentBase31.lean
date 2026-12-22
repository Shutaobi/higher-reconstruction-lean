import HigherReconstruction.DiagonalBRTVActualKoszulAttachmentColumns31

/-! Actual triangular attachment at the second column of a strict
map into Cone(f). The graded carrier is the original product A×E;
the original second-column differential is the off-diagonal entry. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B E : KoszulBounded31 F} {f : A ⟶ B} (b : E ⟶ nativeKoszulCone31 f)

def nativeKoszulAttCochain31 : Cochain.{u,u} (P k I) where
  X i := A.base.cochain.X i × E.base.cochain.X i
  d i := ((A.base.cochain.d i).comp (LinearMap.fst _ _ _) +
      (nativeKoszulAttSecond31 b i).comp (LinearMap.snd _ _ _)).prod
    ((E.base.cochain.d i).comp (LinearMap.snd _ _ _))
  dd i x := by
    apply Prod.ext
    · change A.base.cochain.d (i+1)
        (A.base.cochain.d i x.1 + nativeKoszulAttSecond31 b i x.2) +
      nativeKoszulAttSecond31 b (i+1) (E.base.cochain.d i x.2) = 0
      rw [map_add,A.base.cochain.dd,zero_add,← nativeKoszulAttSecond_d31]
      exact add_neg_cancel _
    · exact E.base.cochain.dd i x.2

def nativeKoszulAttBase31 : BoundedCoh (P k I) :=
  { nativeKoszulProdBase31 A E with cochain := nativeKoszulAttCochain31 b }

theorem nativeKoszulAtt_d31 (i : ℤ) (x : (nativeKoszulAttBase31 b).cochain.X i) :
    (nativeKoszulAttBase31 b).cochain.d i x =
      (A.base.cochain.d i x.1 + nativeKoszulAttSecond31 b i x.2,E.base.cochain.d i x.2) := rfl

theorem nativeKoszulAtt_cast31 {i j : ℤ} (e : i=j)
    (x : (nativeKoszulAttBase31 b).cochain.X i) :
    castComponent (nativeKoszulAttBase31 b) e x =
      (castComponent A.base e x.1,castComponent E.base e x.2) := by
  cases e
  rfl

#print axioms nativeKoszulAttCochain31
#print axioms nativeKoszulAtt_d31
#print axioms nativeKoszulAtt_cast31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
