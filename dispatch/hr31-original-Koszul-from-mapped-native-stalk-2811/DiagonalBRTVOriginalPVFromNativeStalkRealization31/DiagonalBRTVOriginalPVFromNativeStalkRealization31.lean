import HigherReconstruction.DiagonalBRTVSelectedCommonCohLocalization31

/-! Exact model boundary for applying the native PV calculation to the
original S.coh.  Only the native side of SelectedCommonCohLocalization31
is used. An actual ordinary-stalk marking on a functor out of the native
second quotient suffices; full faithfulness, equivalence, and PV on S
are not required. The existence of this realization for arbitrary S
is not asserted. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
set_option maxRecDepth 4700

/-- A comparison of the actual quotient, with its ordinary finite-module
arrows identified with the original chosen projection, not just its labels. -/
structure OriginalNativeStalkRealization31 (S : Singularity k R) where
  fromNative : SecondDerived31 R ⥤ OriginalTableHZero31 S.model
  ordinary : selectedCohNative31 R ⋙ fromNative ≅ OriginalCohCat31.projectionFunctor31 S

private theorem transportedHom_natural31 {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {X Y : C} (f : X ⟶ Y) :
    (e.app X).inv ≫ (F.map f ≫ (e.app Y).hom) = G.map f := by
  have t : F.map f ≫ (e.app Y).hom = (e.app X).hom ≫ G.map f :=
    e.hom.naturality f
  rw [t, ← CategoryTheory.Category.assoc, (e.app X).inv_hom_id, CategoryTheory.Category.id_comp]

variable {I : Type u} [Fintype I] [DecidableEq I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : DiagonalMixed.Splits F b) (S : Singularity k R) (J : OriginalNativeStalkRealization31 S)

omit [DecidableEq I] in
def selectedPVOriginalIsoOfNative31 (hF : F ≠ 0) :
    (OriginalCohCat31.projectionFunctor31 S).obj ⟨s.cokernel (point hb)⟩ ≅
      (OriginalCohCat31.projectionFunctor31 S).obj ⟨Coh.residue R⟩ :=
  let X : OriginalCohCat31 R := ⟨s.cokernel (point hb)⟩
  let Y : OriginalCohCat31 R := ⟨Coh.residue R⟩
  let α : X ⟶ Y := selectedCohAlpha31 s h hb
  letI : IsIso ((selectedCohNative31 R).map α) := selectedCohNative_inverts31 s h hb hF
  (J.ordinary.app X).symm.trans
    ((J.fromNative.mapIso (asIso ((selectedCohNative31 R).map α))).trans (J.ordinary.app Y))

omit [DecidableEq I] in
theorem selectedPVOriginalIsoOfNative_hom31 (hF : F ≠ 0) :
    (selectedPVOriginalIsoOfNative31 s h hb S J hF).hom =
      (OriginalCohCat31.projectionFunctor31 S).map (selectedCohAlpha31 s h hb) :=
  transportedHom_natural31 J.ordinary (selectedCohAlpha31 s h hb)

omit [DecidableEq I] in
theorem originalKoszul_of_nativeStalkRealization31 (s : Fibre k R F) (S : Singularity k R)
    (J : OriginalNativeStalkRealization31 S) : Koszul s S := by
  intro _ hF h b hb
  let i := selectedPVOriginalIsoOfNative31 s h hb S J hF
  have e : i.hom = S.coh.fromMap (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb) :=
    selectedPVOriginalIsoOfNative_hom31 s h hb S J hF
  rw [← e]
  exact ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩

omit [DecidableEq I] in
theorem selectedPVOriginal_same_as_given31 (pv : Koszul s S) (p : Parameters k I) (hF : F ≠ 0) :
    selectedPVOriginalIsoOfNative31 s h hb S J hF = selectedCohOriginalIso31 s h hb S pv p hF := by
  apply CategoryTheory.Iso.ext
  exact selectedPVOriginalIsoOfNative_hom31 s h hb S J hF

#print axioms selectedPVOriginalIsoOfNative31
#print axioms selectedPVOriginalIsoOfNative_hom31
#print axioms originalKoszul_of_nativeStalkRealization31
#print axioms selectedPVOriginal_same_as_given31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
