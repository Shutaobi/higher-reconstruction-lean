import HigherReconstruction.DiagonalBRTVNativeDerivedConeHomotopySquare31
import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusion31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! A change of representative by the displayed native homotopy does
not change the marked standard cone on the same endpoints: the old
literal block square has inverse from the opposite homotopy and
fixes both the inclusion and the positive shifted source projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Cochain)
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

private theorem actualNativeConeHomotopyMark_chainExt31 {X Y : Cochain.{u,u} R}
    {a b : Chain X Y} (h : ∀ i x, a.app i x = b.app i x) : a = b := by
  have hh : a.app = b.app := funext (fun i => LinearMap.ext (h i))
  cases a
  cases b
  cases hh
  rfl

variable (f g : A ⟶ B)
variable (H : ∀ i : ℤ, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
variable (hH : ∀ i x, f.app (i+1) x - g.app (i+1) x =
  B.cochain.d i (H i x) + H (i+1) (A.cochain.d (i+1) x))

def actualNativeChainConeHomotopyMarkedIso31 : chainCone31 f ≅ chainCone31 g := by
  let H' : ∀ i : ℤ, A.cochain.X (i+1) →ₗ[R] B.cochain.X i := fun i => -(H i)
  have hH' : ∀ i x, g.app (i+1) x - f.app (i+1) x =
      B.cochain.d i (H' i x) + H' (i+1) (A.cochain.d (i+1) x) := by
    intro i x
    change g.app (i+1) x - f.app (i+1) x =
      B.cochain.d i (-(H i x)) + -(H (i+1) (A.cochain.d (i+1) x))
    rw [map_neg]
    calc
      _ = -(f.app (i+1) x - g.app (i+1) x) := by abel
      _ = _ := by rw [hH i x]; abel
  refine (show chainCone31 f ≅ chainCone31 g from {
    hom := nativeChainConeSquare31 f g (𝟙 A) (𝟙 B) H hH
    inv := nativeChainConeSquare31 g f (𝟙 A) (𝟙 B) H' hH'
    hom_inv_id := ?_
    inv_hom_id := ?_ })
  · apply actualNativeConeHomotopyMark_chainExt31
    intro i x
    change B.cochain.X i × A.cochain.X (i+1) at x
    rcases x with ⟨b,a⟩
    change ((b + H i a + -(H i a),a) : B.cochain.X i × A.cochain.X (i+1)) = (b,a)
    rw [add_assoc, add_neg_cancel, add_zero]
  · apply actualNativeConeHomotopyMark_chainExt31
    intro i x
    change B.cochain.X i × A.cochain.X (i+1) at x
    rcases x with ⟨b,a⟩
    change ((b + -(H i a) + H i a,a) : B.cochain.X i × A.cochain.X (i+1)) = (b,a)
    rw [add_assoc, neg_add_cancel, add_zero]

theorem actualNativeChainConeHomotopyMarkedIso_target31 :
    actualNativeChainConeTargetInclusion31 f ≫ (actualNativeChainConeHomotopyMarkedIso31 f g H hH).hom =
      actualNativeChainConeTargetInclusion31 g := by
  apply actualNativeConeHomotopyMark_chainExt31
  intro i b
  change ((b + H i 0,0) : B.cochain.X i × A.cochain.X (i+1)) = (b,0)
  rw [map_zero, add_zero]

theorem actualNativeChainConeHomotopyMarkedIso_source31 :
    (actualNativeChainConeHomotopyMarkedIso31 f g H hH).hom ≫ actualNativeChainConeSourceProjection31 g =
      actualNativeChainConeSourceProjection31 f := by
  apply actualNativeConeHomotopyMark_chainExt31
  intro i x
  rfl

#print axioms actualNativeChainConeHomotopyMarkedIso31
#print axioms actualNativeChainConeHomotopyMarkedIso_target31
#print axioms actualNativeChainConeHomotopyMarkedIso_source31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
