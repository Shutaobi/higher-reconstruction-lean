import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31
import HigherReconstruction.DiagonalBRTVNativeBoundedShift31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The underlying cone of a strict K-map is the existing bounded
native chain cone. Its second term is the real signed +1 shift.
These are pointwise reads of that model, before assigning the
actual diagonal ε-action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

def nativeKoszulConeBase31 (f : A ⟶ B) : BoundedCoh (P k I) :=
  chainCone31 (show A.base ⟶ B.base from f.val)

theorem nativeKoszulCone_cast31 (f : A ⟶ B) {i j : ℤ} (e : i=j)
    (x : (nativeKoszulConeBase31 f).cochain.X i) :
    castComponent (nativeKoszulConeBase31 f) e x =
      (castComponent B.base e x.1,castComponent (nativeShift31 A.base 1) e x.2) := by
  cases e
  rfl

theorem nativeKoszulCone_d31 (f : A ⟶ B) (i : ℤ)
    (x : (nativeKoszulConeBase31 f).cochain.X i) :
    (nativeKoszulConeBase31 f).cochain.d i x =
      (B.base.cochain.d i x.1 + f.val.app (i+1) x.2,
        (nativeShift31 A.base 1).cochain.d i x.2) := by
  change (B.base.cochain.d i x.1 + f.val.app (i+1) x.2,-(A.base.cochain.d (i+1) x.2)) =
    (B.base.cochain.d i x.1 + f.val.app (i+1) x.2,
      degreeSign (P k I) 1 • castComponent A.base
        (rfl : (i+1)+1=(i+1)+1) (A.base.cochain.d (i+1) x.2))
  simp [degreeSign,castComponent]

theorem nativeKoszul_chain_app_cast31 (f : A ⟶ B) {i j : ℤ} (e : i=j)
    (x : A.base.cochain.X i) :
    f.val.app j (castComponent A.base e x) = castComponent B.base e (f.val.app i x) := by
  cases e
  rfl

#print axioms nativeKoszulConeBase31
#print axioms nativeKoszulCone_cast31
#print axioms nativeKoszulCone_d31
#print axioms nativeKoszul_chain_app_cast31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
