import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusionFactorNull31
import HigherReconstruction.DiagonalBRTVNativeConePredecessorAcyclicTarget31
import HigherReconstruction.DiagonalBRTVNativeConePredecessorNullComp31
import HigherReconstruction.DiagonalBRTVNativeLeftRoof31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! Convert each displayed native target roof to a source roof for the
same first-derived arrow. Use the same target denominator, its actual
acyclic cone, and the signed predecessor of the corresponding numerator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open DiagonalEnriched (Acyclic)
open NativeHomotopy (NativeHomotopic qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeQAc_sourceRoof_of_targetRoof31 {M N U : BoundedCoh R}
    (x : (qAc R).obj M ⟶ (qAc R).obj N)
    (a : M ⟶ U) (s : N ⟶ U) (hs : (quasiIso R) s)
    (hx : x ≫ (qAc R).map s = (qAc R).map a) :
    ∃ (T : BoundedCoh R) (p : T ⟶ M) (b : T ⟶ N), (quasiIso R) p ∧
      (qAc R).map p ≫ x = (qAc R).map b := by
  let C := chainCone31 s
  let i : U ⟶ C := actualNativeChainConeTargetInclusion31 s
  let k : M ⟶ C := a ≫ i
  let T := nativeShift31 (chainCone31 k) (-1)
  let p : T ⟶ M := actualNativeChainConePredecessorProjection31 k
  have hC : Acyclic C.cochain := (chainCone31_acyclic_iff s).mpr hs
  have hp : (quasiIso R) p := actualNativeConePred_quasi_of_acyclicTarget31 k hC
  have hNull : NativeHomotopic (A:=T) (B:=C) ((p ≫ a) ≫ i)
      (actualNativeConePredZeroChain31 T C) := by
    rw [CategoryTheory.Category.assoc]
    exact actualNativeConePred_comp_nativeNull31 k
  obtain ⟨b,hb⟩ := actualNativeConeTargetInclusion_factorNativeNull31 (p ≫ a) s hNull
  letI : IsIso ((qAc R).map s) := qAc_inverts s hs
  refine ⟨T,p,b,hp,?_⟩
  apply (cancel_mono ((qAc R).map s)).mp
  calc
    _ = (qAc R).map (p ≫ a) := by
      rw [CategoryTheory.Category.assoc,hx,← CategoryTheory.Functor.map_comp]
    _ = (qAc R).map (b ≫ s) := qAc_eq_of_nativeHomotopy hb
    _ = _ := CategoryTheory.Functor.map_comp (qAc R) b s

theorem actualNativeQAc_every_arrow_has_sourceRoof31 {M N : BoundedCoh R}
    (x : (qAc R).obj M ⟶ (qAc R).obj N) :
    ∃ (T : BoundedCoh R) (p : T ⟶ M) (b : T ⟶ N), (quasiIso R) p ∧
      (qAc R).map p ≫ x = (qAc R).map b := by
  obtain ⟨U,a,s,hs,hx⟩ := NativeLeftRoof31.every_arrow_has_native_left_roof x
  exact actualNativeQAc_sourceRoof_of_targetRoof31 x a s hs hx

#print axioms actualNativeQAc_sourceRoof_of_targetRoof31
#print axioms actualNativeQAc_every_arrow_has_sourceRoof31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
