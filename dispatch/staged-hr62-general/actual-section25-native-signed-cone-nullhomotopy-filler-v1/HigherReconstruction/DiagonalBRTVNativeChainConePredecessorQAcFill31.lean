import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorNullFill31
import HigherReconstruction.DiagonalBRTVNativeKbTrueLeftCalculus31

/-! Fill over one original raw denominator when its actual predecessor
obstruction vanishes in qAc. The common post-quasi is used only to
produce the chain homotopy; inverting it returns to the same target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

open NativeHomotopy (NativeHomotopic qAc_map_eq_iff_postHomotopy31 qAc_eq_of_nativeHomotopy)

theorem actualNativeConePred_qAcFill31 {A B Y : BoundedCoh R} (f : A ⟶ B) (c : A ⟶ Y)
    (h : (qAc R).map (actualNativeChainConePredecessorProjection31 f ≫ c) =
      (qAc R).map (actualNativeConePredZeroChain31 _ _)) :
    ∃ t : (qAc R).obj B ⟶ (qAc R).obj Y, (qAc R).map f ≫ t = (qAc R).map c := by
  let V := nativeShift31 (chainCone31 f) (-1)
  let p : V ⟶ A := actualNativeChainConePredecessorProjection31 f
  obtain ⟨T, u, hu, h0⟩ := (qAc_map_eq_iff_postHomotopy31 (R:=R)
    (p ≫ c) (actualNativeConePredZeroChain31 V Y)).1 h
  have h1 : NativeHomotopic (A:=V) (B:=T) (p ≫ (c ≫ u))
      (actualNativeConePredZeroChain31 V T) := by
    obtain ⟨H, hH⟩ := h0
    refine ⟨H, ?_⟩
    intro i x
    let P : Chain V.cochain A.cochain := p
    let C : Chain A.cochain Y.cochain := c
    let U : Chain Y.cochain T.cochain := u
    have hh := hH i x
    change U.app (i+1) (C.app (i+1) (P.app (i+1) x)) - U.app (i+1) 0 =
      T.cochain.d i (H i x) + H (i+1) (V.cochain.d (i+1) x) at hh
    change U.app (i+1) (C.app (i+1) (P.app (i+1) x)) - 0 =
      T.cochain.d i (H i x) + H (i+1) (V.cochain.d (i+1) x)
    simpa only [map_zero] using hh
  obtain ⟨t, ht⟩ := actualNativeConePred_nullFill31 f (c ≫ u) h1
  have ht' : (qAc R).map (c ≫ u) = (qAc R).map (f ≫ t) := qAc_eq_of_nativeHomotopy ht
  haveI : IsIso ((qAc R).map u) := qAc_inverts u hu
  refine ⟨(qAc R).map t ≫ inv ((qAc R).map u), ?_⟩
  apply (cancel_mono ((qAc R).map u)).mp
  calc
    _ = (qAc R).map (f ≫ t) := by
      simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = (qAc R).map (c ≫ u) := ht'.symm
    _ = _ := Functor.map_comp _ _ _

#print axioms actualNativeConePred_qAcFill31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
