import HigherReconstruction.GZEndAugmented
import HigherReconstruction.PeifferStable
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The surviving character of the actual one-curve End quotient
descends from the chosen augmentation without a Brown list, a separate
character witness, or a radical-square quotient comparison. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

local notation "Λ" => Module.End R (R × M)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "K₀" => (RingHom.ker (AlgHom.toRingHom q₀))

private def originalStableCornerKerAlgEquiv : (Λ ⧸ K₀) ≃ₐ[k] A₀ :=
  Ideal.quotientKerAlgEquivOfSurjective (f:=q₀) ((Standard.C R M).laws k).onto

variable [IsLocalRing R] {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

def originalEndSurvivingScalar : Λ →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : Option Unit => k) (some ())).comp D.π

private theorem originalEndSurvivingScalar_free_zero :
    originalEndSurvivingScalar D (Standard.C R M).e = 0 := by
  change (D.π ((Standard.C R M).data k).e) (some ()) = 0
  rw [← D.free]
  refine (congrFun (D.section_law _) (some ())).trans ?_
  simp

private theorem originalEndSurvivingScalar_zero_of_read_zero (x : Λ) (hx : q₀ x = 0) :
    originalEndSurvivingScalar D x = 0 := by
  let g := originalEndSurvivingScalar D
  refine ((Standard.C R M).laws k).sums (fun z : Λ => g z = 0)
    (map_zero g) ?_ ?_ x hx
  · intro u v
    have he : g (Standard.C R M).e = 0 := originalEndSurvivingScalar_free_zero D
    rw [map_mul g,map_mul g,he,mul_zero,zero_mul]
  · intro u v hu hv
    rw [map_add g,hu,hv,add_zero]

private def originalStableSurvivingScalarOnKerQuot : (Λ ⧸ K₀) →ₐ[k] k :=
  Ideal.Quotient.liftₐ K₀ (originalEndSurvivingScalar D)
    (fun x hx => originalEndSurvivingScalar_zero_of_read_zero D x (RingHom.mem_ker.mp hx))

def originalStableSurvivingScalar : A₀ →ₐ[k] k :=
  (originalStableSurvivingScalarOnKerQuot D).comp
    (originalStableCornerKerAlgEquiv (k:=k) (R:=R) (M:=M)).symm.toAlgHom

/-- Read on the exact original Corner.read, without replacing its target. -/
theorem originalStableSurvivingScalar_read (x : Λ) :
    originalStableSurvivingScalar D (q₀ x) = D.π x (some ()) := by
  let E := originalStableCornerKerAlgEquiv (k:=k) (R:=R) (M:=M)
  let j : Λ →ₐ[k] Λ ⧸ K₀ := Ideal.Quotient.mkₐ k K₀
  have h : E (j x) = q₀ x := rfl
  have h' : E.symm (q₀ x) = j x := E.injective ((E.apply_symm_apply _).trans h.symm)
  change originalStableSurvivingScalarOnKerQuot D (E.symm (q₀ x)) = _
  calc
    _ = originalStableSurvivingScalarOnKerQuot D (j x) :=
      congrArg (originalStableSurvivingScalarOnKerQuot D) h'
    _ = _ := rfl

theorem originalStableSurvivingScalar_surjective :
    Function.Surjective (originalStableSurvivingScalar D) :=
  fun c => ⟨algebraMap k A₀ c, (originalStableSurvivingScalar D).commutes c⟩

#print axioms originalStableSurvivingScalar
#print axioms originalStableSurvivingScalar_read
#print axioms originalStableSurvivingScalar_surjective
end HigherReconstruction.FiniteQuotient.Recognition
end
