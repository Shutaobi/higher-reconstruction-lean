import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstTheta
import HigherReconstruction.DiagonalBRTVSYStalkFoldPV
import HigherReconstruction.DiagonalBRTVNativeKbLocalization

/-! The literal Fold-cokernel isomorphism and its actual entry arrow:
first in the native chain category, then over the same K^b[Wb^-1] model
and in the first Chen--Wang Yoneda target at the three literal stalks.
The equality in the singular window is a stage-zero calculation, not
a construction of the full comparison or an invocation of Cor. 7.5. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FoldFirstTheta
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (cls)
open StalkBounded (object)
open BoundedCoh (qAc qAcLift quasiIso)
open BoundedCoh.NativeHomotopy (Kbounded chainToKb kbToDerived Wb kbStrictUP kbToDerived_on_chain)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u v w
variable {R : Type u} [CommRing R]

private theorem stalkChain_ext_zero {M N : Coh R}
    {f g : Chain (StalkComplex.single M) (StalkComplex.single N)}
    (h : f.app 0 = g.app 0) : f = g := by
  have ha : f.app = g.app := by
    funext i
    by_cases hi : i = 0
    · subst i
      exact h
    · letI := StalkComplex.nonzero_degree_trivial N i hi
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      change fa = ga at ha
      subst ga
      rfl

variable {k I : Type u} [Field k] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "C₀" => s.cokernel (point hb)
local notation "E₀" => s.entryCok (Z2.fold (point hb))
local notation "K₀" => Coh.residue R

def foldArrow : object C₀ ⟶ object E₀ :=
  StalkComplex.morphism (M:=C₀) (N:=E₀) (s.isoCok (point hb)).toLinearMap

def unfoldArrow : object E₀ ⟶ object C₀ :=
  StalkComplex.morphism (M:=E₀) (N:=C₀) (s.isoCok (point hb)).symm.toLinearMap

def entryArrow : object E₀ ⟶ object K₀ :=
  StalkComplex.morphism (M:=E₀) (N:=K₀) (FoldPV.entryAug s h hb)

/-- The specified Fold equivalence, with its inverse, already exists
before either localization. This is not an isomorphism of the PV map. -/
def foldChainIso : object C₀ ≅ object E₀ where
  hom := foldArrow s hb
  inv := unfoldArrow s hb
  hom_inv_id := by
    change Chain.comp (unfoldArrow s hb) (foldArrow s hb) =
      Chain.id (StalkComplex.single C₀)
    apply stalkChain_ext_zero (M:=C₀) (N:=C₀)
    exact LinearMap.ext fun x => (s.isoCok (point hb)).symm_apply_apply x
  inv_hom_id := by
    change Chain.comp (foldArrow s hb) (unfoldArrow s hb) =
      Chain.id (StalkComplex.single E₀)
    apply stalkChain_ext_zero (M:=E₀) (N:=E₀)
    exact LinearMap.ext fun x => (s.isoCok (point hb)).apply_symm_apply x

theorem selected_chain_through_fold :
    SelectedFirstLocalization.selectedArrow s h hb = foldArrow s hb ≫ entryArrow s h hb := by
  change SelectedFirstLocalization.selectedArrow s h hb =
    Chain.comp (entryArrow s h hb) (foldArrow s hb)
  apply stalkChain_ext_zero (M:=C₀) (N:=K₀)
  apply LinearMap.ext
  intro x
  change s.comparison h hb x =
    s.comparison h hb ((s.isoCok (point hb)).symm ((s.isoCok (point hb)) x))
  rw [LinearEquiv.symm_apply_apply]

/-- The inverse in the first Yoneda target is the Theta of the very
same linear inverse, not an arbitrary chosen inverse or a reader. -/
def foldThetaIso :
    FirstTheta.object k C₀ ≅ FirstTheta.object k E₀ where
  hom := FirstTheta.thetaChain k (M:=C₀) (N:=E₀) (foldArrow s hb)
  inv := FirstTheta.thetaChain k (M:=E₀) (N:=C₀) (unfoldArrow s hb)
  hom_inv_id := calc
    _ = FirstTheta.thetaChain k (M:=C₀) (N:=C₀)
        (Chain.comp (unfoldArrow s hb) (foldArrow s hb)) :=
      (FirstTheta.thetaChain_comp k (foldArrow s hb) (unfoldArrow s hb)).symm
    _ = FirstTheta.thetaChain k (Chain.id (StalkComplex.single C₀)) :=
      congrArg (FirstTheta.thetaChain k (M:=C₀) (N:=C₀)) (foldChainIso s hb).hom_inv_id
    _ = _ := FirstTheta.thetaChain_id k C₀
  inv_hom_id := calc
    _ = FirstTheta.thetaChain k (M:=E₀) (N:=E₀)
        (Chain.comp (foldArrow s hb) (unfoldArrow s hb)) :=
      (FirstTheta.thetaChain_comp k (unfoldArrow s hb) (foldArrow s hb)).symm
    _ = FirstTheta.thetaChain k (Chain.id (StalkComplex.single E₀)) :=
      congrArg (FirstTheta.thetaChain k (M:=E₀) (N:=E₀)) (foldChainIso s hb).inv_hom_id
    _ = _ := FirstTheta.thetaChain_id k E₀

theorem selected_theta_through_fold :
    FirstTheta.thetaChain k (M:=C₀) (N:=K₀) (SelectedFirstLocalization.selectedArrow s h hb) =
      (foldThetaIso s hb).hom ≫ FirstTheta.thetaChain k (M:=E₀) (N:=K₀) (entryArrow s h hb) := by
  calc
    _ = FirstTheta.thetaChain k (M:=C₀) (N:=K₀)
          (foldArrow s hb ≫ entryArrow s h hb) :=
      congrArg (fun f : object C₀ ⟶ object K₀ => FirstTheta.thetaChain k (M:=C₀) (N:=K₀) f)
        (selected_chain_through_fold s h hb)
    _ = _ := FirstTheta.thetaChain_comp k (foldArrow s hb) (entryArrow s h hb)

theorem selected_theta_stageZero_fold :
    SelectedFirstTheta.stageZeroClass k
        (FirstTheta.thetaChain k (M:=C₀) (N:=K₀) (SelectedFirstLocalization.selectedArrow s h hb)) =
      cls (GenericLimitHZero.cochainWindow k C₀ K₀) 0 (FoldPV.foldedCycle s h hb) :=
  (SelectedFirstTheta.selectedTheta_window k s h hb).trans
    (FoldPV.folded_theta_hzero s h hb).symm

omit [IsLocalRing R] in
theorem fold_kb_forward_inverse :
    (kbToDerived R).map ((chainToKb R).map (foldArrow s hb)) = (qAc R).map (foldArrow s hb) ∧
    (kbToDerived R).map ((chainToKb R).map (unfoldArrow s hb)) = (qAc R).map (unfoldArrow s hb) :=
  ⟨kbToDerived_on_chain (foldArrow s hb), kbToDerived_on_chain (unfoldArrow s hb)⟩

/-- Naturality on the fixed factors for a genuine Wb-inverting functor,
not on a substituted three-term window. This does not supply such a
functor on all Yoneda objects; the endpoint calculation is above. -/
theorem selected_lift_through_fold {D : Type v} [Category.{w} D]
    (G : Kbounded R ⥤ D) (hG : (Wb R).IsInvertedBy G) :
    ((kbStrictUP R D).lift G hG).map (SelectedFirstLocalization.selectedAc s h hb) =
      G.map ((chainToKb R).map (foldArrow s hb)) ≫ G.map ((chainToKb R).map (entryArrow s h hb)) := by
  have hGF : (quasiIso R).IsInvertedBy ((chainToKb R) ⋙ G) :=
    (MorphismProperty.IsInvertedBy.map_iff
      (W:=quasiIso R) (F:=chainToKb R) (G:=G)).1 hG
  calc
    _ = ((chainToKb R) ⋙ G).map (SelectedFirstLocalization.selectedArrow s h hb) :=
      SelectedFirstLocalization.selectedAc_descends s h hb ((chainToKb R) ⋙ G) hGF
    _ = ((chainToKb R) ⋙ G).map (foldArrow s hb ≫ entryArrow s h hb) :=
      congrArg (fun f : object C₀ ⟶ object K₀ => ((chainToKb R) ⋙ G).map f)
        (selected_chain_through_fold s h hb)
    _ = _ := ((chainToKb R) ⋙ G).map_comp (foldArrow s hb) (entryArrow s h hb)

#print axioms foldChainIso
#print axioms selected_chain_through_fold
#print axioms foldThetaIso
#print axioms selected_theta_through_fold
#print axioms selected_theta_stageZero_fold
#print axioms fold_kb_forward_inverse
#print axioms selected_lift_through_fold
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FoldFirstTheta
end
