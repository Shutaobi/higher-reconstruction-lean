import HigherReconstruction.DiagonalBRTVActualKoszulFiniteResolved31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionFactorQuasi31
import HigherReconstruction.DiagonalBRTVActualKoszulSourceRoofCover31
import HigherReconstruction.DiagonalBRTVNativeLeftRoof31

/-! Fullness of the same native R→K first-derived functor: refine
the original K source roof by the actual finite resolution; both
of its original arrows factor through the one canonical reduction.
The genuine denominator remains quasi in the original R category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [IsDomain (P k I)] [IsNoetherianRing (P k I)] (hF : F ≠ 0)

include hF in
theorem nativeKoszulDerived_full31 : (nativeKoszulDerived31 s).Full where
  map_surjective := by
    intro X Y z
    obtain ⟨A,rfl⟩ := (Localization.Construction.objEquiv (quasiIso R)).surjective X
    obtain ⟨B,rfl⟩ := (Localization.Construction.objEquiv (quasiIso R)).surjective Y
    let Q := q31 F
    let L := qAc R
    let G := nativeKoszulDerived31 s
    change Q.obj (nativeKoszulObj31 s A) ⟶ Q.obj (nativeKoszulObj31 s B) at z
    obtain ⟨U,t,f,ht,_,hz⟩ := nativeKoszul_every_arrow_has_actual_source_roof31 z
    obtain ⟨V,p,hp,hη⟩ := nativeKoszulFiniteResolved31 s hF U
    let η := nativeKoszulReductionUnit31 s V
    let tr := nativeKoszulReductionFactor31 s (p ≫ t)
    let fr := nativeKoszulReductionFactor31 s (p ≫ f)
    have htr : quasiIso R tr :=
      nativeKoszulReductionFactor_quasi31 s (p ≫ t) hη ((show Quasi t.val from ht).comp hp)
    letI : IsIso (L.map tr) := qAc_inverts tr htr
    letI : IsIso (Q.map η) := q31_inverts (F:=F) η hη
    letI : IsIso (Q.map (nativeKoszulHom31 s tr)) :=
      q31_inverts (F:=F) _ ((nativeKoszulFunctor_quasi_iff31 s tr).2 htr)
    have hT : Q.map η ≫ Q.map (nativeKoszulHom31 s tr) = Q.map p ≫ Q.map t := by
      rw [← Q.map_comp,← Q.map_comp,nativeKoszulReductionFactor_read31]
    have hF' : Q.map η ≫ Q.map (nativeKoszulHom31 s fr) = Q.map p ≫ Q.map f := by
      rw [← Q.map_comp,← Q.map_comp,nativeKoszulReductionFactor_read31]
    have hQ : Q.map (nativeKoszulHom31 s tr) ≫ z = Q.map (nativeKoszulHom31 s fr) := by
      apply (cancel_epi (Q.map η)).mp
      calc
        Q.map η ≫ (Q.map (nativeKoszulHom31 s tr) ≫ z) = (Q.map p ≫ Q.map t) ≫ z := by
          rw [← Category.assoc,hT]
        _ = Q.map p ≫ Q.map f := by rw [Category.assoc,hz]
        _ = _ := hF'.symm
    let x := inv (L.map tr) ≫ L.map fr
    have hx : L.map tr ≫ x = L.map fr := IsIso.hom_inv_id_assoc _ _
    have hG := congrArg G.map hx
    rw [G.map_comp,nativeKoszulDerived_map31 s tr,nativeKoszulDerived_map31 s fr] at hG
    exact ⟨x,(cancel_epi (Q.map (nativeKoszulHom31 s tr))).mp (hG.trans hQ.symm)⟩

#print axioms nativeKoszulDerived_full31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
