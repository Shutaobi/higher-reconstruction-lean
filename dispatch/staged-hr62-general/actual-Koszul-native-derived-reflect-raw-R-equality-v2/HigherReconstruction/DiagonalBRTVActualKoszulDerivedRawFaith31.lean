import HigherReconstruction.DiagonalBRTVActualKoszulFiniteResolved31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionFactorQuasi31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionHomotopy31
import HigherReconstruction.DiagonalBRTVActualKoszulRightRead31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyWhisker31

/-! The actual R/K functor reflects equality on two displayed raw
R arrows after qAc. A true strict K homotopy after a quasi source
denominator is refined by the actual finite resolution and then
descends through the same canonical reduction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
open BoundedCoh.NativeHomotopy (qAc_eq_of_nativeHomotopy)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [IsDomain (P k I)] [IsNoetherianRing (P k I)] (hF : F ≠ 0)

include hF in
theorem nativeKoszulDerived_reflects_rawEq31 {A B : BoundedCoh R} (f g : A ⟶ B)
    (h : (q31 F).map (nativeKoszulHom31 s f) = (q31 F).map (nativeKoszulHom31 s g)) :
    (qAc R).map f = (qAc R).map g := by
  obtain ⟨U,t,ht,hh⟩ := (nativeKoszul_q31_map_eq_iff_preHomotopy31 F
    (nativeKoszulHom31 s f) (nativeKoszulHom31 s g)).1 h
  obtain ⟨V,p,hp,hη⟩ := nativeKoszulFiniteResolved31 s hF U
  let v := p ≫ t
  let r := nativeKoszulReductionFactor31 s v
  have hr : quasiIso R r :=
    nativeKoszulReductionFactor_quasi31 s v hη ((show Quasi t.val from ht).comp hp)
  have hm : nativeKoszulHomotopyRel31 F (v ≫ nativeKoszulHom31 s f) (v ≫ nativeKoszulHom31 s g) := by
    simpa only [v,Category.assoc] using nativeKoszulHomotopy_compLeft31 p hh
  have hR := nativeKoszulReductionFactor_homotopic31 s
    (v ≫ nativeKoszulHom31 s f) (v ≫ nativeKoszulHom31 s g) hm
  rw [nativeKoszulReductionFactor_comp31,nativeKoszulReductionFactor_comp31] at hR
  letI : IsIso ((qAc R).map r) := qAc_inverts r hr
  apply (cancel_epi ((qAc R).map r)).mp
  rw [← (qAc R).map_comp,← (qAc R).map_comp]
  exact qAc_eq_of_nativeHomotopy hR

#print axioms nativeKoszulDerived_reflects_rawEq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
