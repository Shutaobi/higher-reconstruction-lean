import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVSYStalkKernelFiniteResolution31

/-! The actual stalk projection X⊕P→X with P finite projective has an
actual perfect cone. The kernel is literally P via the second coordinate. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open CategoryTheory BoundedCoh
open DiagonalTower (Chain Cover Quasi)
universe u
variable {R : Type u} [CommRing R]
variable (M P : Coh R)
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def stableProdCoh31 : Coh R where
  M := M.M × P.M
  finite := by
    letI := M.finite
    letI := P.finite
    infer_instance

abbrev stableProdFst31 : (stableProdCoh31 M P).M →ₗ[R] M.M :=
  LinearMap.fst R M.M P.M

def stableProdFstKer31 :
    P.M ≃ₗ[R] (LinearMap.ker (stableProdFst31 M P) : Type u) where
  toFun z := ⟨(0,z),LinearMap.mem_ker.mpr rfl⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (LinearMap.mem_ker.mp z.property).symm rfl)
  map_add' z w := Subtype.ext (Prod.ext (zero_add (0:M.M)).symm rfl)
  map_smul' r z := Subtype.ext (Prod.ext (smul_zero r : r • (0:M.M) = 0).symm rfl)

theorem stableProdFstKer_finite31 :
    Module.Finite R (LinearMap.ker (stableProdFst31 M P)) := by
  letI := P.finite
  exact Module.Finite.of_surjective (stableProdFstKer31 M P).toLinearMap
    (stableProdFstKer31 M P).surjective

theorem stableStalk_projective31 (hP : Module.Projective R P.M) :
    NativeBoundedProjective31 (object P) := by
  intro i
  by_cases hz : i = 0
  · subst i
    exact hP
  · letI : Subsingleton ((object P).cochain.X i) :=
      StalkComplex.nonzero_degree_trivial P i hz
    exact Module.Projective.of_split (0 : (object P).cochain.X i →ₗ[R] R)
      (0 : R →ₗ[R] (object P).cochain.X i)
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

theorem stableStalkFst_kernelResolution31 (hP : Module.Projective R P.M) :
    ordinaryKernelFiniteResolution31 (stableProdFst31 M P) (stableProdFstKer_finite31 M P) := by
  let U := ordinaryKernelCoh31 (stableProdFst31 M P) (stableProdFstKer_finite31 M P)
  letI := hP
  have hU : Module.Projective R U.M := Module.Projective.of_equiv (stableProdFstKer31 M P)
  refine ⟨object U,stableStalk_projective31 U hU,Chain.id (object U).cochain,Cover.quasi ?_⟩
  constructor
  · intro i y
    exact ⟨y,rfl⟩
  · intro i x _ hx
    change x = 0 at hx
    exact ⟨0,(map_zero _).trans hx.symm,map_zero _⟩

theorem stableStalkFst_perfect31 (hP : Module.Projective R P.M) :
    (perfectCone31 R)
      (StalkComplex.morphism (M:=stableProdCoh31 M P) (N:=M) (stableProdFst31 M P)) := by
  change nativePerfectK31 R (ordinaryStalkCone31 (stableProdFst31 M P))
  exact ordinaryStalkCone31_perfect_of_finite_resolution (stableProdFst31 M P)
    (stableProdFstKer_finite31 M P) (fun x => ⟨(x,0),rfl⟩) (stableStalkFst_kernelResolution31 M P hP)

#print axioms stableProdFstKer31
#print axioms stableStalk_projective31
#print axioms stableStalkFst_kernelResolution31
#print axioms stableStalkFst_perfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
