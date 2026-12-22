import HigherReconstruction.DiagonalBRTVInputs
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31
import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedKernelResolution31

/-! The actual native selected finite projective resolution supplies
one specific isomorphism in the existing common second localization.
A functor to the *chosen* original table and a natural ordinary stalk
readback then identify its original marked forward map and inverse.
No native-to-original dg embedding or construction of this functor
is claimed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open CategoryTheory BoundedCoh BoundedQuotient SYStalk.StalkBounded
open SYStalk.SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {R : Type u} [CommRing R]

/-- Actual ordinary stalk, first at the quasi-isomorphism localization
and then at the literal perfect-cone localization. -/
abbrev commonPerfStalkObj31 (M : Coh R) : SecondDerived31 R :=
  (qPerf31 R).obj ((qAc R).obj (object M))

def commonPerfStalkMap31 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    commonPerfStalkObj31 M ⟶ commonPerfStalkObj31 N :=
  (qPerf31 R).map ((qAc R).map (show object M ⟶ object N from SYStalk.StalkComplex.morphism f))

variable (k : Type u) [Field k] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}

/-- Naturality is required on ordinary linear maps between the actual
stalks, not on arbitrary replacement objects or arbitrary H⁰ classes.
In particular there is no separate premise about the selected alpha. -/
structure CommonPerfOriginalStalkReadback31 (S : Singularity k R)
    (J : SecondDerived31 R ⥤ Table.OriginalHZeroObj31 (S.model.dg)) where
  mark (M : Coh R) :
    J.obj (commonPerfStalkObj31 M) ≅ (⟨S.coh.atModule M⟩ : Table.OriginalHZeroObj31 (S.model.dg))
  natural {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    J.map (commonPerfStalkMap31 f) ≫ (mark N).hom =
      (mark M).hom ≫ (show (⟨S.coh.atModule M⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ⟶
        (⟨S.coh.atModule N⟩ : Table.OriginalHZeroObj31 (S.model.dg)) from S.coh.fromMap (M:=M) (N:=N) f)

variable (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "Kₚ" => nativePerfectK31 R
local notation "Res₀" => ordinaryKernelFiniteResolution31 (s.comparison h hb)
  (selectedComparisonKernelFinite31 k s h hb)

theorem commonPerfStalkMap31_selected :
    commonPerfStalkMap31 (M:=M₀) (N:=N₀) (s.comparison h hb) =
      (qPerf31 R).map (selectedAc s h hb) := rfl

/-- On both target sides the isomorphism is the image of this *same*
one in the common localization. -/
def selectedCommonPerfIsoFromResolution31 (res : Res₀) :
    commonPerfStalkObj31 M₀ ≅ commonPerfStalkObj31 N₀ :=
  selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_of_kernelResolution k s h hb res)

theorem selectedCommonPerfIsoFromResolution31_native_hom (res : Res₀) :
    (wordImageAfterPerf31 k).map (selectedCommonPerfIsoFromResolution31 k s h hb res).hom =
      selectedWordHZero31 k Kₚ s h hb :=
  (wordImageAfterPerf_selected31 k s h hb)

variable (S : Singularity k R) (J : SecondDerived31 R ⥤ Table.OriginalHZeroObj31 (S.model.dg))
variable (η : CommonPerfOriginalStalkReadback31 k S J)

def originalSelectedIsoFromResolution31 (res : Res₀) :
    (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ≅ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) :=
  (((η.mark M₀).symm.trans (J.mapIso (selectedCommonPerfIsoFromResolution31 k s h hb res))).trans
    (η.mark N₀))

theorem originalSelectedIsoFromResolution31_hom (res : Res₀) :
    (originalSelectedIsoFromResolution31 k s h hb S J η res).hom =
      S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb) := by
  let A : Table.OriginalHZeroObj31 (S.model.dg) := ⟨S.coh.atModule M₀⟩
  let B : Table.OriginalHZeroObj31 (S.model.dg) := ⟨S.coh.atModule N₀⟩
  let e := η.mark M₀
  let j := η.mark N₀
  let a : A ⟶ B := S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb)
  let q := selectedCommonPerfIsoFromResolution31 k s h hb res
  have hn : J.map q.hom ≫ j.hom = e.hom ≫ a := η.natural (M:=M₀) (N:=N₀) (s.comparison h hb)
  change (e.inv ≫ J.map q.hom) ≫ j.hom = a
  calc
    _ = e.inv ≫ (J.map q.hom ≫ j.hom) := CategoryTheory.Category.assoc _ _ _
    _ = e.inv ≫ (e.hom ≫ a) := congrArg (fun x => e.inv ≫ x) hn
    _ = (e.inv ≫ e.hom) ≫ a := (CategoryTheory.Category.assoc _ _ _).symm
    _ = a := by rw [e.inv_hom_id, CategoryTheory.Category.id_comp]

theorem originalSelectedIsoFromResolution31_inv (res : Res₀) :
    (originalSelectedIsoFromResolution31 k s h hb S J η res).inv =
      (η.mark N₀).inv ≫
        (J.map (selectedCommonPerfIsoFromResolution31 k s h hb res).inv ≫ (η.mark M₀).hom) := rfl

theorem originalSelectedIsoFromResolution31_inv_unique (res : Res₀)
    (g : (S.model.dg).Hom (S.coh.atModule N₀) (S.coh.atModule M₀) 0)
    (hg : (S.model.dg).comp (zero_add (0:ℤ))
      (S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb)) g = (S.model.dg).ident (S.coh.atModule N₀)) :
    (originalSelectedIsoFromResolution31 k s h hb S J η res).inv = g := by
  let A : Table.OriginalHZeroObj31 (S.model.dg) := ⟨S.coh.atModule M₀⟩
  let B : Table.OriginalHZeroObj31 (S.model.dg) := ⟨S.coh.atModule N₀⟩
  let E : A ≅ B := originalSelectedIsoFromResolution31 k s h hb S J η res
  let g' : B ⟶ A := g
  have hE : E.hom = S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb) :=
    originalSelectedIsoFromResolution31_hom k s h hb S J η res
  have hgg : g' ≫ E.hom = 𝟙 B := by
    change (S.model.dg).comp (zero_add (0:ℤ)) E.hom g = (S.model.dg).ident (S.coh.atModule N₀)
    rw [hE]
    exact hg
  change E.inv = g'
  calc
    E.inv = (𝟙 B) ≫ E.inv := (CategoryTheory.Category.id_comp _).symm
    _ = (g' ≫ E.hom) ≫ E.inv := congrArg (fun x : B ⟶ B => x ≫ E.inv) hgg.symm
    _ = g' ≫ (E.hom ≫ E.inv) := CategoryTheory.Category.assoc _ _ _
    _ = g' := by rw [E.hom_inv_id, CategoryTheory.Category.comp_id]

#print axioms commonPerfStalkMap31_selected
#print axioms selectedCommonPerfIsoFromResolution31_native_hom
#print axioms originalSelectedIsoFromResolution31_hom
#print axioms originalSelectedIsoFromResolution31_inv
#print axioms originalSelectedIsoFromResolution31_inv_unique
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
