import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization
import HigherReconstruction.DiagonalCohomology
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! An actual arrow reader for the first localization, obtained by
descending native degree-zero cohomology. On the two original stalks
it reads the same map as the literal arity-zero Theta representative.
This does not construct the full Yoneda target or identify general
morphisms of the first localization with module morphisms. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstCohomology
open CategoryTheory
open DiagonalTower (Chain Quasi)
open DiagonalEnriched (boundaries boundary_at)
open DiagonalClasses (cycles exacts H cls cls_eq onH onH_cls)
open BoundedCoh (FirstDerived quasiIso qAc qAcLift qAc_lift_map)
open StalkBounded (object)

universe u
variable {R : Type u} [CommRing R]

/-- Native cohomology of the same bounded complexes as the source of qAc. -/
def hZeroFunctor (R : Type u) [CommRing R] : BoundedCoh R ⥤ ModuleCat.{u} R where
  obj A := ModuleCat.of R (H A.cochain 0)
  map {A B} f := ModuleCat.ofHom (onH (show Chain A.cochain B.cochain from f) 0)
  map_id A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (exacts A.cochain 0).mkQ_surjective z
    change onH (Chain.id A.cochain) 0 (cls A.cochain 0 x) = cls A.cochain 0 x
    rw [onH_cls] <;> rfl
  map_comp {A B C} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (exacts A.cochain 0).mkQ_surjective z
    change onH (Chain.comp g f) 0 (cls A.cochain 0 x) =
      onH g 0 (onH f 0 (cls A.cochain 0 x))
    simp only [onH_cls] <;> rfl

theorem hZeroFunctor_inverts (R : Type u) [CommRing R] :
    (quasiIso R).IsInvertedBy (hZeroFunctor R) := by
  intro A B f hf
  change Quasi (show Chain A.cochain B.cochain from f) at hf
  exact (DiagonalClasses.iso f hf 0).toModuleIso.isIso_hom

def hZeroDerived (R : Type u) [CommRing R] : FirstDerived R ⥤ ModuleCat.{u} R :=
  qAcLift (hZeroFunctor R) (hZeroFunctor_inverts R)

theorem hZeroDerived_map_qAc {A B : BoundedCoh R} (f : A ⟶ B) :
    (hZeroDerived R).map ((qAc R).map f) = (hZeroFunctor R).map f :=
  qAc_lift_map (hZeroFunctor R) (hZeroFunctor_inverts R) f

private def stalkCycle (M : Coh R) (x : M.M) : cycles (object M).cochain 0 :=
  ⟨x, rfl⟩

/-- Send x to the class of x in the original [0] complex. -/
def stalkHZeroIn (M : Coh R) : M.M →ₗ[R] H (object M).cochain 0 :=
  (cls (object M).cochain 0).comp {
    toFun := stalkCycle M
    map_add' := by intros; apply Subtype.ext; rfl
    map_smul' := by intros; apply Subtype.ext; rfl }

theorem stalkHZeroIn_bijective (M : Coh R) : Function.Bijective (stalkHZeroIn M) := by
  constructor
  · intro x y h
    have hb : x-y ∈ boundaries (object M).cochain ((-1 : ℤ)+1) :=
      (cls_eq (stalkCycle M x) (stalkCycle M y)).1 h
    obtain ⟨w, hw⟩ := (boundary_at (D:=(object M).cochain) (n:=(-1 : ℤ)) _).1 hb
    change (0 : M.M) = x-y at hw
    exact sub_eq_zero.mp hw.symm
  · intro z
    obtain ⟨x, hx⟩ := (exacts (object M).cochain 0).mkQ_surjective z
    refine ⟨x.val, ?_⟩
    change cls (object M).cochain 0 (stalkCycle M x.val) = z
    have e : stalkCycle M x.val = x := Subtype.ext rfl
    exact (congrArg (cls (object M).cochain 0) e).trans hx

def stalkHZeroEquiv (M : Coh R) : M.M ≃ₗ[R] H (object M).cochain 0 :=
  LinearEquiv.ofBijective (stalkHZeroIn M) (stalkHZeroIn_bijective M)

theorem hZeroDerived_stalk_compute {M N : Coh R} (f : M.M →ₗ[R] N.M) (x : M.M) :
    ((hZeroDerived R).map ((qAc R).map
        (show object M ⟶ object N from StalkComplex.morphism f))).hom
      (stalkHZeroEquiv M x) = stalkHZeroEquiv N (f x) := by
  rw [hZeroDerived_map_qAc] <;> rfl

section Selected
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

variable {k I : Type u} [Field k] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R

/-- The ordinary reader of the actual first-quotient arrow agrees with
the literal arity-zero row of the selected finite-stalk Theta. -/
theorem selectedAc_theta_read (x : (C₀).M) :
    (stalkHZeroEquiv K₀).symm
      (((hZeroDerived R).map (SelectedFirstLocalization.selectedAc s h hb)).hom
        (stalkHZeroEquiv C₀ x)) =
      (show (K₀).M from StalkComplex.thetaZero k (StalkComplex.selectedChain k s h hb) x) := by
  have hmap :
      ((hZeroDerived R).map (SelectedFirstLocalization.selectedAc s h hb)).hom
        (stalkHZeroEquiv C₀ x) =
      stalkHZeroEquiv K₀ (s.comparison h hb x) :=
    hZeroDerived_stalk_compute (M:=C₀) (N:=K₀) (s.comparison h hb) x
  calc
    _ = (stalkHZeroEquiv K₀).symm (stalkHZeroEquiv K₀ (s.comparison h hb x)) :=
      congrArg (fun a => (stalkHZeroEquiv K₀).symm a) hmap
    _ = _ := (stalkHZeroEquiv K₀).symm_apply_apply (s.comparison h hb x)
end Selected

#print axioms hZeroFunctor_inverts
#print axioms hZeroDerived_map_qAc
#print axioms stalkHZeroIn_bijective
#print axioms hZeroDerived_stalk_compute
#print axioms selectedAc_theta_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstCohomology
end
