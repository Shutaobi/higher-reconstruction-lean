import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31

/-! A common-source formulation of the selected original marked arrow.
Only a genuine factor on the first ordinary localization, its
perfect-cone inversion, and its exact ordinary readback are asked for.
In particular this does not ask for a Word → original S dg equivalence
merely to transport the inverse of the specific comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open CategoryTheory BoundedCoh BoundedQuotient SYStalk.StalkBounded
open SYStalk.SelectedFirstLocalization (selectedAc)
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (S : Singularity k R) (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "Kₚ" => nativePerfectK31 R

variable (G : FirstDerived R ⥤ Table.OriginalHZeroObj31 (S.model.dg))
variable (iG : (perfectCone31 R).IsInvertedBy (qAc R ⋙ G))
variable (a : (S.model.dg).Match (G.obj ((qAc R).obj (object M₀))).val (S.coh.atModule M₀))
variable (c : (S.model.dg).Match (G.obj ((qAc R).obj (object N₀))).val (S.coh.atModule N₀))

def originalCohHZeroFunctor31 : WordOrdinaryCohObj31 R ⥤ Table.OriginalHZeroObj31 (S.model.dg) where
  obj m := ⟨S.coh.atModule m.moduleObj⟩
  map {m n} f := S.coh.fromMap (M:=m.moduleObj) (N:=n.moduleObj) f
  map_id m := S.coh.one m.moduleObj
  map_comp {m n t} f g := S.coh.mul (M:=m.moduleObj) (N:=n.moduleObj) (T:=t.moduleObj) f g

def originalSelectedFromFirst31 : (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ⟶ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) :=
  ((Table.originalHZeroMatchIso31 (S.model.dg) a).inv ≫ G.map (selectedAc s h hb)) ≫
    (Table.originalHZeroMatchIso31 (S.model.dg) c).hom

def originalSelectedFromCommonPerfIso31 (hc : Kₚ (selectedNativeCone31 k s h hb)) : (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ≅ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) :=
  (((Table.originalHZeroMatchIso31 (S.model.dg) a).symm.trans
    ((qPerfLift31 G iG).mapIso (selectedCommonPerfIso31 k s h hb hc))).trans
    (Table.originalHZeroMatchIso31 (S.model.dg) c))

theorem originalSelectedFromCommonPerfIso31_hom (hc : Kₚ (selectedNativeCone31 k s h hb)) :
    (originalSelectedFromCommonPerfIso31 k S s h hb G iG a c hc).hom =
      originalSelectedFromFirst31 S s h hb G a c := by
  change ((Table.originalHZeroMatchIso31 (S.model.dg) a).inv ≫
      (qPerfLift31 G iG).map ((selectedCommonPerfIso31 k s h hb hc).hom)) ≫
        (Table.originalHZeroMatchIso31 (S.model.dg) c).hom =
    ((Table.originalHZeroMatchIso31 (S.model.dg) a).inv ≫ G.map (selectedAc s h hb)) ≫
      (Table.originalHZeroMatchIso31 (S.model.dg) c).hom
  rw [selectedCommonPerfIso31_hom,qPerf_lift_map31 G iG]

theorem originalSelectedFromCommonPerfIso31_inv (hc : Kₚ (selectedNativeCone31 k s h hb)) :
    (originalSelectedFromCommonPerfIso31 k S s h hb G iG a c hc).inv =
      (Table.originalHZeroMatchIso31 (S.model.dg) c).inv ≫
        ((qPerfLift31 G iG).map ((selectedCommonPerfIso31 k s h hb hc).inv) ≫
          (Table.originalHZeroMatchIso31 (S.model.dg) a).hom) := rfl

theorem originalSelectedFromCommonPerfIso31_marked (hc : Kₚ (selectedNativeCone31 k s h hb))
    (hmark : originalSelectedFromFirst31 S s h hb G a c =
      S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb)) :
    ∃ i : (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ≅ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)), i.hom = S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb) :=
  ⟨originalSelectedFromCommonPerfIso31 k S s h hb G iG a c hc,
    (originalSelectedFromCommonPerfIso31_hom k S s h hb G iG a c hc).trans hmark⟩

#print axioms originalCohHZeroFunctor31
#print axioms originalSelectedFromCommonPerfIso31_hom
#print axioms originalSelectedFromCommonPerfIso31_inv
#print axioms originalSelectedFromCommonPerfIso31_marked
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
