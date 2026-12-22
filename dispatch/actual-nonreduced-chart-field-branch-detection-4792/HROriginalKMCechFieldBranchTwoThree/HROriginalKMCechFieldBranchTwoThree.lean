import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Two and three branches are the only multiplicities of the
actual original closed-fibre normalization on an affine chart. -/
noncomputable section
namespace HigherReconstruction.HROriginalKMCechFieldBranch
universe u
variable {A B C D F : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Field F]

private theorem branchKernel_le_of_nil (m : A →+* F) {J : Ideal A}
    (h : ∀ x ∈ J, IsNilpotent x) : J ≤ RingHom.ker m := by
  intro x hx
  obtain ⟨n,hn⟩ := (h x hx).map m
  exact RingHom.mem_ker.mpr (pow_eq_zero hn)

private theorem fieldFactor_of_ker_le (f : A →+* B) (hf : Function.Surjective f)
    (m : A →+* F) (h : RingHom.ker f ≤ RingHom.ker m) :
    ∃ g : B →+* F, g.comp f = m :=
  ⟨f.liftOfSurjective hf ⟨m,h⟩,f.liftOfRightInverse_comp (Function.surjInv hf) (Function.rightInverse_surjInv hf) ⟨m,h⟩⟩

theorem closedFieldFactor_two (f : A →+* B) (g : A →+* C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x=0 → g x=0 → IsNilpotent x) (m : A →+* F) :
    (∃ f' : B →+* F, f'.comp f = m) ∨ (∃ g' : C →+* F, g'.comp g = m) := by
  have hJ : RingHom.ker f ⊓ RingHom.ker g ≤ RingHom.ker m :=
    branchKernel_le_of_nil m (fun x hx => h x (RingHom.mem_ker.mp hx.1) (RingHom.mem_ker.mp hx.2))
  have hm : (RingHom.ker m).IsPrime := RingHom.ker_isPrime m
  exact (hm.inf_le.mp hJ).imp (fieldFactor_of_ker_le f hf m) (fieldFactor_of_ker_le g hg m)

theorem closedFieldFactor_three (f : A →+* B) (g : A →+* C) (h : A →+* D)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hh : Function.Surjective h)
    (hn : ∀ x, f x=0 → g x=0 → h x=0 → IsNilpotent x) (m : A →+* F) :
    (∃ f' : B →+* F, f'.comp f = m) ∨ (∃ g' : C →+* F, g'.comp g = m) ∨
      (∃ h' : D →+* F, h'.comp h = m) := by
  have hJ : RingHom.ker f ⊓ (RingHom.ker g ⊓ RingHom.ker h) ≤ RingHom.ker m :=
    branchKernel_le_of_nil m (fun x hx => hn x (RingHom.mem_ker.mp hx.1)
      (RingHom.mem_ker.mp hx.2.1) (RingHom.mem_ker.mp hx.2.2))
  have hm : (RingHom.ker m).IsPrime := RingHom.ker_isPrime m
  exact (hm.inf_le.mp hJ).imp (fieldFactor_of_ker_le f hf m)
    (fun h => (hm.inf_le.mp h).imp (fieldFactor_of_ker_le g hg m) (fieldFactor_of_ker_le _ hh m))

#print axioms closedFieldFactor_two
#print axioms closedFieldFactor_three
end HigherReconstruction.HROriginalKMCechFieldBranch
