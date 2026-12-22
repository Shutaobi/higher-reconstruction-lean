import HigherReconstruction.DiagonalBRTVNativeStalkRoofTruncQuasi31
import HigherReconstruction.DiagonalBRTVNativeStalkRoofTruncChainEq31
import HigherReconstruction.DiagonalBRTVNativeLeftRoof31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! The original ordinary stalk arrow is onto at the actual first
localization. Use the original target-denominator roof, the same
lower-cut postcomposition and explicit cancellation. No assertion
about arrows after the second (perfect) localization is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
open DiagonalTower DiagonalEnriched
universe u
variable {R : Type u} [CommRing R]

open CategoryTheory BoundedCoh

theorem actualNativeQAcStalkMapsOnto31 (M N : Coh R) :
    Function.Surjective (fun f : M.M →ₗ[R] N.M =>
      (qAc R).map (show StalkBounded.object M ⟶ StalkBounded.object N from
        StalkComplex.morphism f)) := by
  intro u
  obtain ⟨U, g, s, hs, he⟩ := NativeLeftRoof31.every_arrow_has_native_left_roof u
  let G : Chain (StalkComplex.single M) U.cochain := g
  let S : Chain (StalkComplex.single N) U.cochain := s
  have hS : Quasi S := hs
  let f := actualNativeStalkRoofLinearLift31 G S hS
  let m : StalkBounded.object M ⟶ StalkBounded.object N := StalkComplex.morphism f
  let V := nativeGoodTruncBounded31 U.cochain 0 U.upper U.finiteTerm
    (fun i hi => U.outside i (.inr hi))
  let t : U ⟶ V := nativeGoodTruncProj31 U.cochain 0
  have ht : (quasiIso R) t := actualNativeStalkRoofTruncQuasi31 S hS
  have hc : (m ≫ s) ≫ t = g ≫ t := actualNativeStalkRoofTruncChainEq31 G S hS
  haveI : IsIso ((qAc R).map s) := qAc_inverts s hs
  haveI : IsIso ((qAc R).map t) := qAc_inverts t ht
  refine ⟨f, ?_⟩
  change (qAc R).map m = u
  apply (cancel_mono ((qAc R).map s)).mp
  apply (cancel_mono ((qAc R).map t)).mp
  calc
    _ = (qAc R).map ((m ≫ s) ≫ t) := by simp only [Functor.map_comp]
    _ = (qAc R).map (g ≫ t) :=
      congrArg (fun x : StalkBounded.object M ⟶ V => (qAc R).map x) hc
    _ = _ := by rw [Functor.map_comp, he]

#print axioms actualNativeQAcStalkMapsOnto31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
