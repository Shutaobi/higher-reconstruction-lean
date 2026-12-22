import HigherReconstruction.DiagonalBRTVNativeStalkSignedShiftOrderIso31
import HigherReconstruction.DiagonalBRTVNativeChainConeShiftIso31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The actual shifted cone and its actual outgoing projection have a
commutative square; the two second slots match with exactly degreeSign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeStalkConeShiftOutgoing_chain_ext31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeStalkConeShiftOutgoingSquare31 {M : Coh R} {B : BoundedCoh R}
    (f : object M ⟶ B) (r : ℤ) :
    actualNativeChainConeSourceProjection31 (actualNativeConeShiftMap31 f r) ≫
      (actualNativeStalkSignedShiftOrderIso31 M r).hom =
      (actualNativeChainConeShiftIso31 f r).hom ≫
        actualNativeConeShiftMap31 (actualNativeChainConeSourceProjection31 f) r := by
  apply actualNativeStalkConeShiftOutgoing_chain_ext31
  intro i x
  change B.cochain.X (i+r) × (object M).cochain.X ((i+1)+r) at x
  rcases x with ⟨b,a⟩
  let w : Chain (nativeShift31 (chainCone31 f) r).cochain
      (nativeShift31 (nativeShift31 (object M) 1) r).cochain :=
    actualNativeConeShiftMap31 (actualNativeChainConeSourceProjection31 f) r
  exact (congrArg (fun z => w.app i z) (actualNativeChainConeShiftIso_hom_app31 f r i b a)).symm

theorem actualNativeStalkConeShiftOutgoingSquare_normalized31 {M : Coh R} {B : BoundedCoh R}
    (f : object M ⟶ B) (r : ℤ) :
    actualNativeChainConeSourceProjection31 (actualNativeConeShiftMap31 f r) ≫
      (actualNativeStalkConeShiftOutgoingTargetIso31 M r).hom =
      (actualNativeChainConeShiftIso31 f r).hom ≫
        (actualNativeConeShiftMap31 (actualNativeChainConeSourceProjection31 f) r ≫
          (actualNativeStalkShiftOneThenIso31 M r).hom) := by
  change actualNativeChainConeSourceProjection31 (actualNativeConeShiftMap31 f r) ≫
    ((actualNativeStalkSignedShiftOrderIso31 M r).hom ≫ (actualNativeStalkShiftOneThenIso31 M r).hom) = _
  rw [← CategoryTheory.Category.assoc, actualNativeStalkConeShiftOutgoingSquare31 (M:=M) f r,
    CategoryTheory.Category.assoc]

#print axioms actualNativeStalkConeShiftOutgoingSquare31
#print axioms actualNativeStalkConeShiftOutgoingSquare_normalized31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
