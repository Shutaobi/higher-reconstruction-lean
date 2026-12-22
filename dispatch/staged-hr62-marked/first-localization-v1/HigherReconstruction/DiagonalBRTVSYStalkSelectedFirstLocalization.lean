import HigherReconstruction.DiagonalBRTVSYStalkSelectedQInput
import Mathlib.CategoryTheory.Localization.Construction

/-! The ordinary derived localization of the native bounded coherent
complexes and the image of the actual selected arrow. This is a
categorical localization at Quasi, not a construction of the second dg
quotient or an identification of it with the word model. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory
open DiagonalTower (Cochain Chain Quasi)
universe u v w

namespace BoundedCoh
variable {R : Type u} [CommRing R]

private theorem chain_ext_app {A B : Cochain.{u,u} R} {f g : Chain A B}
    (h : f.app = g.app) : f = g := by
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      change fa = ga at h
      subst ga
      rfl

instance boundedChainCategory : Category.{u} (BoundedCoh R) where
  Hom A B := Chain A.cochain B.cochain
  id A := Chain.id A.cochain
  comp f g := Chain.comp g f
  id_comp f := by
    apply chain_ext_app
    funext i
    exact LinearMap.ext (fun _ => rfl)
  comp_id f := by
    apply chain_ext_app
    funext i
    exact LinearMap.ext (fun _ => rfl)
  assoc f g h := by
    apply chain_ext_app
    funext i
    exact LinearMap.ext (fun _ => rfl)

/-- Actual degreewise cohomology isomorphisms of native bounded chains. -/
def quasiIso (R : Type u) [CommRing R] : MorphismProperty (BoundedCoh R) :=
  fun _ _ f => Quasi f

abbrev FirstDerived (R : Type u) [CommRing R] := (quasiIso R).Localization
abbrev qAc (R : Type u) [CommRing R] : BoundedCoh R ⥤ FirstDerived R := (quasiIso R).Q

theorem qAc_inverts : (quasiIso R).IsInvertedBy (qAc R) := (quasiIso R).Q_inverts

variable {D : Type v} [Category.{w} D]

def qAcLift (G : BoundedCoh R ⥤ D) (hG : (quasiIso R).IsInvertedBy G) :
    FirstDerived R ⥤ D := Localization.Construction.lift G hG

theorem qAc_lift_fac (G : BoundedCoh R ⥤ D) (hG : (quasiIso R).IsInvertedBy G) :
    (qAc R) ⋙ qAcLift G hG = G := Localization.Construction.fac G hG

theorem qAc_lift_map (G : BoundedCoh R ⥤ D) (hG : (quasiIso R).IsInvertedBy G)
    {A B : BoundedCoh R} (f : A ⟶ B) :
    (qAcLift G hG).map ((qAc R).map f) = G.map f :=
  eq_of_heq (Functor.hcongr_hom (qAc_lift_fac G hG) f)
end BoundedCoh

namespace SYStalk.SelectedFirstLocalization
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open StalkBounded (object)
open BoundedCoh (FirstDerived qAc qAcLift quasiIso)
open BoundedQuotient (zeroWord)
variable {k R I : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R

def selectedArrow : object C₀ ⟶ object K₀ := StalkComplex.selectedChain k s h hb

/-- The checked word's length-zero cochain is exactly the source arrow. -/
theorem selected_word_of_arrow (K : BoundedCoh R → Prop) :
    SelectedQInput.selectedWord s h hb K = zeroWord k K
      (BoundedCoh.ofChain (A:=object C₀) (B:=object K₀) (selectedArrow s h hb)).val := rfl

theorem selected_chain_of_cycle :
    selectedArrow s h hb =
      BoundedCoh.chainFromCycle (A:=object C₀) (B:=object K₀)
        (SelectedQInput.selectedCycle s h hb).val
        (SelectedQInput.selectedCycle s h hb).property :=
  ((BoundedCoh.nativeCycles (object C₀) (object K₀)).left_inv
    (StalkComplex.selectedChain k s h hb)).symm

def selectedAc : (qAc R).obj (object C₀) ⟶ (qAc R).obj (object K₀) :=
  (qAc R).map (selectedArrow s h hb)

theorem selectedAc_descends {D : Type v} [Category.{w} D]
    (G : BoundedCoh R ⥤ D) (hG : (quasiIso R).IsInvertedBy G) :
    (qAcLift G hG).map (selectedAc s h hb) = G.map (selectedArrow s h hb) :=
  BoundedCoh.qAc_lift_map G hG (selectedArrow s h hb)

#print axioms BoundedCoh.qAc_inverts
#print axioms BoundedCoh.qAc_lift_fac
#print axioms selected_word_of_arrow
#print axioms selected_chain_of_cycle
#print axioms selectedAc_descends
end SYStalk.SelectedFirstLocalization
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
