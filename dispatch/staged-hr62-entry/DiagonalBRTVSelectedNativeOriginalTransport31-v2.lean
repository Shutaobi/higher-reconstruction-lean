import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedCone31
import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedProjectedFold31

/-! The actual native two-sided inverse transports to the exact selected
arrow of the original S once a given functor has its specified marked
Fold readback. This checks the arrow and its inverse, rather than
assuming that matching the two endpoints alone identifies the arrow.
It does not construct the comparison functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open CategoryTheory BoundedCoh BoundedQuotient SYStalk.StalkBounded
open DiagonalClasses (cls)
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (S : Singularity k R) (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "M₀" => s.cokernel (point hb)
local notation "E₀" => s.entryCok (Z2.fold (point hb))
local notation "N₀" => Coh.residue R
local notation "Kₚ" => nativePerfectK31 R

variable (J : WordHZeroObj31 k Kₚ ⥤ Table.OriginalHZeroObj31 (S.model.dg))
variable (a : (S.model.dg).Match (J.obj (⟨object M₀⟩ : WordHZeroObj31 k Kₚ)).val (S.coh.atModule M₀))
variable (c : (S.model.dg).Match (J.obj (⟨object N₀⟩ : WordHZeroObj31 k Kₚ)).val (S.coh.atModule N₀))

def transportedNativeSelected31 : (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ⟶ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) :=
  ((Table.originalHZeroMatchIso31 (S.model.dg) a).inv ≫ J.map (selectedWordHZero31 k Kₚ s h hb)) ≫
    (Table.originalHZeroMatchIso31 (S.model.dg) c).hom

def transportedNativeSelectedIso31 (hC : Kₚ (selectedNativeCone31 k s h hb)) : (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ≅ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) :=
  (((Table.originalHZeroMatchIso31 (S.model.dg) a).symm.trans
    (J.mapIso (selectedWordHZeroIso31 k s h hb Kₚ hC))).trans
    (Table.originalHZeroMatchIso31 (S.model.dg) c))

theorem transportedNativeSelectedIso31_hom (hC : Kₚ (selectedNativeCone31 k s h hb)) :
    (transportedNativeSelectedIso31 k S s h hb J a c hC).hom =
      transportedNativeSelected31 k S s h hb J a c := by
  change ((Table.originalHZeroMatchIso31 (S.model.dg) a).inv ≫ J.map (selectedWordHZeroIso31 k s h hb Kₚ hC).hom) ≫
    (Table.originalHZeroMatchIso31 (S.model.dg) c).hom =
      ((Table.originalHZeroMatchIso31 (S.model.dg) a).inv ≫ J.map (selectedWordHZero31 k Kₚ s h hb)) ≫
        (Table.originalHZeroMatchIso31 (S.model.dg) c).hom
  rw [selectedWordHZeroIso31_hom]

theorem transportedNativeSelectedIso31_hom_fold (hC : Kₚ (selectedNativeCone31 k s h hb))
    (x : (S.model.dg).ZMap (S.coh.atModule M₀) (S.coh.atModule E₀) 0)
    (y : (S.model.dg).ZMap (S.coh.atModule E₀) (S.coh.atModule N₀) 0)
    (hx : cls ((S.model.dg).hom (S.coh.atModule M₀) (S.coh.atModule E₀)) 0 x =
      S.coh.fromMap (M:=M₀) (N:=E₀) (s.isoCok (point hb)).toLinearMap)
    (hy : cls ((S.model.dg).hom (S.coh.atModule E₀) (S.coh.atModule N₀)) 0 y =
      S.coh.fromMap (M:=E₀) (N:=N₀) (SYStalk.FoldPV.entryAug s h hb))
    (hmark : transportedNativeSelected31 k S s h hb J a c =
      cls ((S.model.dg).hom (S.coh.atModule M₀) (S.coh.atModule N₀)) 0 ((S.model.dg).zcomp (zero_add (0:ℤ)) y x)) :
    (transportedNativeSelectedIso31 k S s h hb J a c hC).hom =
      S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb) :=
  (transportedNativeSelectedIso31_hom k S s h hb J a c hC).trans
    (hmark.trans (projectedSelected_throughFold31 S s h hb x y hx hy))

theorem transportedNativeSelectedIso31_inv_unique (hC : Kₚ (selectedNativeCone31 k s h hb))
    (hmark : transportedNativeSelected31 k S s h hb J a c =
      S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb))
    (g : (S.model.dg).Hom (S.coh.atModule N₀) (S.coh.atModule M₀) 0)
    (hg : (S.model.dg).comp (zero_add (0:ℤ)) (S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb)) g =
      (S.model.dg).ident (S.coh.atModule N₀)) :
    (transportedNativeSelectedIso31 k S s h hb J a c hC).inv = g := by
  let E : (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ≅ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) := transportedNativeSelectedIso31 k S s h hb J a c hC
  let g' : (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ⟶ (⟨S.coh.atModule M₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) := g
  have hh : E.hom = S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb) :=
    (transportedNativeSelectedIso31_hom k S s h hb J a c hC).trans hmark
  have hg' : g' ≫ E.hom = 𝟙 (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) := by
    change (S.model.dg).comp (zero_add (0:ℤ)) E.hom g = (S.model.dg).ident (S.coh.atModule N₀)
    rw [hh]
    exact hg
  change E.inv = g'
  calc
    E.inv = (𝟙 (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg))) ≫ E.inv := (CategoryTheory.Category.id_comp _).symm
    _ = (g' ≫ E.hom) ≫ E.inv := congrArg (fun z : (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) ⟶ (⟨S.coh.atModule N₀⟩ : Table.OriginalHZeroObj31 (S.model.dg)) => z ≫ E.inv) hg'.symm
    _ = g' ≫ (E.hom ≫ E.inv) := CategoryTheory.Category.assoc _ _ _
    _ = g' := by rw [E.hom_inv_id, CategoryTheory.Category.comp_id]

#print axioms transportedNativeSelectedIso31_hom
#print axioms transportedNativeSelectedIso31_hom_fold
#print axioms transportedNativeSelectedIso31_inv_unique
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
