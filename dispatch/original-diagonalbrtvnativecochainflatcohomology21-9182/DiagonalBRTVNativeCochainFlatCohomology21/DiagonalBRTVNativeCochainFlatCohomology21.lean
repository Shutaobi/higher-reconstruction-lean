import HigherReconstruction.DiagonalBRTVNativeCochainFlatCycles21
import Mathlib.LinearAlgebra.Isomorphisms

/-! Flat base change on the original native cohomology. The two quotient
maps on the tensor of the original cycles are surjective with the same
kernel, the tensor image of the original incoming differential. The
equivalence is recorded with its actual class readback. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
open DiagonalTower (Cochain)
open DiagonalClasses (cycles cls exacts)
open scoped TensorProduct
universe u v w
variable {A : Type u} [CommRing A]
variable (B : Type v) [CommRing B] [Algebra A B] [Module.Flat A B]

def nativeFlatCohomologyWithCycleRead21 (D : Cochain.{u,w} A) (n : ℤ) :
    {e : (B ⊗[A] DiagonalClasses.H D (n+1)) ≃ₗ[B]
        DiagonalClasses.H (nativeCoefficientTensor21 B D) (n+1) //
      ∀ t : B ⊗[A] cycles D (n+1),
        e ((cls D (n+1)).baseChange B t) =
          cls (nativeCoefficientTensor21 B D) (n+1) (nativeCoefficientTensorCycles21 B D (n+1) t)} := by
  let D₁ := nativeCoefficientTensor21 B D
  let f := (nativeCochainIncomingCycle21 D n).baseChange B
  let p := (cls D (n+1)).baseChange B
  let q := (cls D₁ (n+1)).comp (nativeCoefficientTensorCycles21 B D (n+1))
  have hP : Function.Exact f p := Module.Flat.lTensor_exact B (nativeCochainIncomingCycle_exact21 D n)
  have hB := nativeCoefficientTensorCycles_bij21 B D (n+1)
  have hQ : Function.Exact f q := by
    intro t
    constructor
    · intro ht
      have hc : cls D₁ (n+1) (nativeCoefficientTensorCycles21 B D (n+1) t) = 0 := ht
      obtain ⟨x,hx⟩ := (nativeCochainIncomingCycle_exact21 D₁ n _).mp hc
      exact ⟨x,hB.injective ((nativeCoefficientTensorCycles_incoming21 B D n x).trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact (nativeCochainIncomingCycle_exact21 D₁ n _).mpr
        ⟨x,(nativeCoefficientTensorCycles_incoming21 B D n x).symm⟩
  have hp : Function.Surjective p := LinearMap.lTensor_surjective B (exacts D (n+1)).mkQ_surjective
  have hq : Function.Surjective q := (exacts D₁ (n+1)).mkQ_surjective.comp hB.surjective
  have hker : LinearMap.ker p = LinearMap.ker q :=
    hP.linearMap_ker_eq.trans hQ.linearMap_ker_eq.symm
  let ep := p.quotKerEquivOfSurjective hp
  let eq := q.quotKerEquivOfSurjective hq
  let ek := Submodule.quotEquivOfEq (LinearMap.ker p) (LinearMap.ker q) hker
  refine ⟨ep.symm.trans (ek.trans eq),?_⟩
  intro t
  have ht : ep.symm (p t) = (LinearMap.ker p).mkQ t :=
    ep.symm_apply_apply ((LinearMap.ker p).mkQ t)
  change eq (ek (ep.symm (p t))) = q t
  exact (congrArg (fun y => eq (ek y)) ht).trans rfl

theorem nativeFlatCohomology_tmul_cls21 (D : Cochain.{u,w} A) (n : ℤ)
    (b : B) (z : cycles D (n+1)) :
    (nativeFlatCohomologyWithCycleRead21 B D n).val (b ⊗ₜ[A] cls D (n+1) z) =
      cls (nativeCoefficientTensor21 B D) (n+1)
        (nativeCoefficientTensorCycles21 B D (n+1) (b ⊗ₜ[A] z)) :=
  (nativeFlatCohomologyWithCycleRead21 B D n).property (b ⊗ₜ[A] z)

#print axioms nativeFlatCohomologyWithCycleRead21
#print axioms nativeFlatCohomology_tmul_cls21

end HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
end
