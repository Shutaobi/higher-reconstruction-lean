import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativeBoundedShift31
import HigherReconstruction.DiagonalBRTVActualKoszulHomRegrade31

/-! The canonical incoming arrow of a rotated native cone sequence:
the actual degree-one second projection is composed with the
actual degree-minus-one signed shift map of that very cone.
The proof uses the native closed composition, not a new triangle
or arbitrary identification of the cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeConePred_regrade_zero31 {A B : BoundedCoh R}
    {p q : ℤ} (e : p=q) : regrade e (0 : Homogeneous A B p) = 0 := by
  cases e
  exact actualRegrade_self31 _ _

private theorem actualNativeConePred_closed_comp31 {A B C : BoundedCoh R}
    {p q : ℤ} (g : Homogeneous B C q) (f : Homogeneous A B p)
    (hg : delta q g = 0) (hf : delta p f = 0) :
    delta (p+q) (compose g f) = 0 := by
  have hleft : compose (0 : Homogeneous B C (q+1)) f = 0 := by
    funext i
    apply LinearMap.ext
    intro x
    simp [compose_eval]
  have hright : compose g (0 : Homogeneous A B (p+1)) = 0 := by
    funext i
    apply LinearMap.ext
    intro x
    simp [compose_eval]
  simp only [delta_compose, hg, hf, hleft, hright,
    actualNativeConePred_regrade_zero31, smul_zero, add_zero]

private def actualNativeChainConeSourceOut31 {A B : BoundedCoh R} (f : A ⟶ B) :
    Homogeneous (chainCone31 f) A 1 :=
  let v := ofChain (A:=A) (B:=B) f
  NativeCone31.sourceOut v.val v.property

private theorem actualNativeChainConeSourceOut_closed31 {A B : BoundedCoh R} (f : A ⟶ B) :
    delta 1 (actualNativeChainConeSourceOut31 f) = 0 :=
  let v := ofChain (A:=A) (B:=B) f
  NativeCone31.sourceOut_closed v.val v.property

def actualNativeChainConePredecessorRep31 {A B : BoundedCoh R} (f : A ⟶ B) :
    Homogeneous (nativeShift31 (chainCone31 f) (-1)) A 0 :=
  regrade (show (-1 : ℤ)+1=0 by decide)
    (compose (actualNativeChainConeSourceOut31 f) (nativeShiftOut31 (chainCone31 f) (-1)))

theorem actualNativeChainConePredecessorRep_closed31 {A B : BoundedCoh R} (f : A ⟶ B) :
    delta 0 (actualNativeChainConePredecessorRep31 f) = 0 := by
  have h := actualNativeConePred_closed_comp31 (actualNativeChainConeSourceOut31 f)
    (nativeShiftOut31 (chainCone31 f) (-1))
    (actualNativeChainConeSourceOut_closed31 f) (nativeShiftOut31_closed (chainCone31 f) (-1))
  simp only [actualNativeChainConePredecessorRep31, actualRegrade_delta31, h,
    actualNativeConePred_regrade_zero31]

def actualNativeChainConePredecessorProjection31 {A B : BoundedCoh R} (f : A ⟶ B) :
    nativeShift31 (chainCone31 f) (-1) ⟶ A :=
  chainFromCycle (actualNativeChainConePredecessorRep31 f)
    (actualNativeChainConePredecessorRep_closed31 f)

#print axioms actualNativeChainConePredecessorRep31
#print axioms actualNativeChainConePredecessorRep_closed31
#print axioms actualNativeChainConePredecessorProjection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
