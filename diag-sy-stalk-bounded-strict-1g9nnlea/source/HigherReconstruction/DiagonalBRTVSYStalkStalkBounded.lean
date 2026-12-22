import HigherReconstruction.DiagonalBRTVBoundedHomUnit
import HigherReconstruction.DiagonalBRTVSYStalkStalkComplex

/-! The original selected finite stalks as literal bounded coherent
complexes, with exactly the ordinary augmentation already checked. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded

open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R]

/-- The same cochain and module instances as StalkComplex.single. -/
def object (M : Coh R) : BoundedCoh R where
  cochain := StalkComplex.single M
  finiteTerm := by
    intro i
    by_cases h : i = 0
    · subst i
      exact M.finite
    · letI : Subsingleton ((StalkComplex.single M).X i) :=
        StalkComplex.nonzero_degree_trivial M i h
      exact Module.Finite.of_surjective
        (0 : R →ₗ[R] (StalkComplex.single M).X i)
        (fun y => ⟨0, Subsingleton.elim _ y⟩)
  lower := 0
  upper := 0
  outside := by
    intro i h
    exact StalkComplex.nonzero_degree_trivial M i (by omega)

theorem object_cochain (M : Coh R) : (object M).cochain = StalkComplex.single M := rfl

variable {M N T : Coh R}

/-- The actual ordinary map is the component of a closed degree-zero map
in the now checked bounded Hom carrier. -/
def ordinary (f : M.M →ₗ[R] N.M) :
    {g : BoundedCoh.Homogeneous (object M) (object N) 0 // BoundedCoh.delta 0 g = 0} :=
  BoundedCoh.nativeCycles (object M) (object N) (StalkComplex.morphism f)

theorem ordinary_zero (f : M.M →ₗ[R] N.M) : (ordinary f).val 0 = f := rfl

theorem ordinary_comp (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M) :
    (ordinary (g.comp f)).val = BoundedCoh.compose (ordinary g).val (ordinary f).val := by
  funext i
  exact (StalkComplex.morphism_comp_app f g i).trans
    (LinearMap.ext fun x => (BoundedCoh.compose_zero (ordinary g).val (ordinary f).val i x).symm)

section Field

variable (k : Type u) [Field k] [Algebra k R]

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

theorem selected_readback (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    StalkComplex.thetaClass k
      (BoundedCoh.chainFromCycle
        (ordinary (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb)).val
        (ordinary (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb)).property) =
      GenericLimitHZero.selectedAugmentation k s h hb := by
  exact StalkComplex.selected_chain_class k s h hb

end Field

#print axioms object_cochain
#print axioms ordinary_zero
#print axioms ordinary_comp
#print axioms selected_readback

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
