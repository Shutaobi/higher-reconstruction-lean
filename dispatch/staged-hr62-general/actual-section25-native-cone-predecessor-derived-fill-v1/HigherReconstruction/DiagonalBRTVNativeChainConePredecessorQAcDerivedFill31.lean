import HigherReconstruction.DiagonalBRTVNativeLeftRoof31
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorQAcFill31

/-! Fill the same signed native predecessor obstruction for an actual
first-derived arrow, not merely for an arrow in the image of one chain.
The native quasi roof postcomposes the fixed target, and its inverse
returns the filler to that same target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open NativeHomotopy (NativeHomotopic qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeConePredZeroPost_qAc31 {V Y U : BoundedCoh R}
    (u : Y ⟶ U) :
    (qAc R).map (actualNativeConePredZeroChain31 V Y) ≫ (qAc R).map u =
      (qAc R).map (actualNativeConePredZeroChain31 V U) := by
  have h : NativeHomotopic (A:=V) (B:=U) (actualNativeConePredZeroChain31 V Y ≫ u)
      (actualNativeConePredZeroChain31 V U) := by
    refine ⟨fun i => 0, ?_⟩
    intro i x
    let U' : Chain Y.cochain U.cochain := u
    change U'.app (i+1) 0 - 0 = U.cochain.d i 0 + 0
    simp only [map_zero, sub_zero, add_zero]
  calc
    _ = (qAc R).map (actualNativeConePredZeroChain31 V Y ≫ u) :=
      (Functor.map_comp (qAc R) _ _).symm
    _ = _ := qAc_eq_of_nativeHomotopy h

theorem actualNativeConePred_qAcDerivedFill31 {A B Y : BoundedCoh R}
    (f : A ⟶ B) (c : (qAc R).obj A ⟶ (qAc R).obj Y)
    (h : (qAc R).map (actualNativeChainConePredecessorProjection31 f) ≫ c =
      (qAc R).map (actualNativeConePredZeroChain31 (nativeShift31 (chainCone31 f) (-1)) Y)) :
    ∃ t : (qAc R).obj B ⟶ (qAc R).obj Y, (qAc R).map f ≫ t = c := by
  let V := nativeShift31 (chainCone31 f) (-1)
  let p : V ⟶ A := actualNativeChainConePredecessorProjection31 f
  obtain ⟨U,a,u,hu,he⟩ := NativeLeftRoof31.every_arrow_has_native_left_roof c
  have hz : (qAc R).map (p ≫ a) = (qAc R).map (actualNativeConePredZeroChain31 V U) := by
    calc
      _ = (qAc R).map p ≫ (qAc R).map a := Functor.map_comp (qAc R) p a
      _ = ((qAc R).map p ≫ c) ≫ (qAc R).map u := by
        rw [Category.assoc, he]
      _ = (qAc R).map (actualNativeConePredZeroChain31 V Y) ≫ (qAc R).map u :=
        congrArg (fun j : (qAc R).obj V ⟶ (qAc R).obj Y => j ≫ (qAc R).map u) h
      _ = _ := actualNativeConePredZeroPost_qAc31 (V:=V) u
  obtain ⟨v,hv⟩ := actualNativeConePred_qAcFill31 f a hz
  haveI : IsIso ((qAc R).map u) := qAc_inverts u hu
  refine ⟨v ≫ inv ((qAc R).map u), ?_⟩
  apply (cancel_mono ((qAc R).map u)).mp
  calc
    _ = (qAc R).map f ≫ v := by
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = (qAc R).map a := hv
    _ = _ := he.symm

#print axioms actualNativeConePredZeroPost_qAc31
#print axioms actualNativeConePred_qAcDerivedFill31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
