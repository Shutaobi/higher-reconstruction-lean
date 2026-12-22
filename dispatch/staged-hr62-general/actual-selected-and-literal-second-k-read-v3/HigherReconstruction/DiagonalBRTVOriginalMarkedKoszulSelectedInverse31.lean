import HigherReconstruction.DiagonalBRTVOriginalMarkedKoszulComparison31
import HigherReconstruction.DiagonalBRTVSelectedCommonCohLocalization31

/-! The same original selected inverse forced by the natural comparison
on ordinary coherent maps.  No inverse comparison assumption and no
new choice of an isomorphism at the marked residue object. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian MvPowerSeries CategoryTheory
open PointRecovery PointRecovery.Morita BoundedCoh BoundedQuotient
universe u
variable {k I R : Type u} [Field k] [Fintype I] [DecidableEq I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (S : Singularity k R)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
variable (pv : Koszul s S) (params : Parameters k I) (hF : F ≠ 0)
variable (G : nativeKoszulSecondDerived31 s ⥤ OriginalTableHZero31 S.model)
variable (η : originalCohToKoszulSecond31 s ⋙ G ≅ OriginalCohCat31.projectionFunctor31 S)
set_option maxRecDepth 4800

theorem originalProjectionKoszul_selected_inverse31 :
    η.inv.app (⟨Coh.residue R⟩ : OriginalCohCat31 R) ≫
      G.map ((nativeKoszulAfterPerf31 s).map
        (selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)).inv) ≫
      η.hom.app (⟨s.cokernel (point hb)⟩ : OriginalCohCat31 R) =
        (selectedCohOriginalIso31 s h hb S pv params hF).inv := by
  let X : OriginalCohCat31 R := ⟨s.cokernel (point hb)⟩
  let Y : OriginalCohCat31 R := ⟨Coh.residue R⟩
  let C := selectedNativeCone31_perfect_actual k s h hb hF
  let a := selectedCommonPerfIso31 k s h hb C
  let P := ((nativeKoszulAfterPerf31 s) ⋙ G).mapIso a
  let i : (OriginalCohCat31.projectionFunctor31 S).obj X ≅
      (OriginalCohCat31.projectionFunctor31 S).obj Y :=
    (η.app X).symm.trans (P.trans (η.app Y))
  have hh :
      i.hom = (selectedCohOriginalIso31 s h hb S pv params hF).hom := by
    change η.inv.app X ≫ G.map ((nativeKoszulAfterPerf31 s).map a.hom) ≫ η.hom.app Y =
      S.coh.fromMap (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb)
    rw [show a.hom = (qPerf31 R).map (SYStalk.SelectedFirstLocalization.selectedAc s h hb)
      from selectedCommonPerfIso31_hom k s h hb C]
    exact originalProjectionKoszul_read31 s S G η (s.comparison h hb)
  have hi : i.inv = (selectedCohOriginalIso31 s h hb S pv params hF).inv :=
    congrArg Iso.inv (Iso.ext hh)
  exact (Category.assoc _ _ _).symm.trans hi

#print axioms originalProjectionKoszul_selected_inverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
