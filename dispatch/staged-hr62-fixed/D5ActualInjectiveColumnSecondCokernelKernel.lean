import D5ActualModuleInjectiveCokernelColumn
import D5ActualModuleCokernelSectionPreimage
import D5ActualModuleMonoSectionInjectivity

/-! The next actual differential of the same injective column, for a
supplied injective presentation of its third cokernel. Its section
kernel on any original open is the literal second-cokernel sections,
read by the original monomorphism into I₂. No RΓ is defined here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {E : X.Modules}

namespace NativeActualModuleInjectiveCokernelColumn
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))

abbrev nextDifferential : P.2.2.J ⟶ next.J :=
  cokernel.π P.2.2.f ≫ next.f

theorem secondCokernel_comp_nextDifferential_zero :
    P.2.2.f ≫ P.nextDifferential next = 0 := by
  change P.2.2.f ≫ (cokernel.π P.2.2.f ≫ next.f) = 0
  rw [← Category.assoc, cokernel.condition, zero_comp]

theorem d₁_comp_nextDifferential_zero : P.d₁ ≫ P.nextDifferential next = 0 := by
  calc
    _ = cokernel.π P.2.1.f ≫ (P.2.2.f ≫ P.nextDifferential next) := Category.assoc _ _ _
    _ = 0 := by rw [P.secondCokernel_comp_nextDifferential_zero next, comp_zero]

def secondCokernelSectionsIntoKernel (V : X.Opensᵒᵖ) :
    ((cokernel P.2.1.f).val.obj V : Type u) →ₗ[↑(X.ringCatSheaf.val.obj V)]
      LinearMap.ker ((P.nextDifferential next).val.app V).hom :=
  LinearMap.codRestrict (LinearMap.ker ((P.nextDifferential next).val.app V).hom)
    (P.2.2.f.val.app V).hom
    (fun z => LinearMap.mem_ker.mpr (congrArg
      (fun f : cokernel P.2.1.f ⟶ next.J => f.val.app V z)
      (P.secondCokernel_comp_nextDifferential_zero next)))

theorem secondCokernelSectionsIntoKernel_bijective (V : X.Opensᵒᵖ) :
    Function.Bijective (P.secondCokernelSectionsIntoKernel next V) := by
  letI : Mono P.2.2.f := P.2.2.mono
  constructor
  · intro x y e
    exact nativeActualModuleMono_sectionInjective P.2.2.f V (congrArg Subtype.val e)
  · rcases V with ⟨W⟩
    intro z
    let Q : X.Modules := cokernel P.2.1.f
    let J : X.Modules := P.2.2.J
    let m : Q ⟶ J := P.2.2.f
    letI : Mono m := P.2.2.mono
    let q : J ⟶ cokernel m := cokernel.π m
    let n : cokernel m ⟶ next.J := next.f
    letI : Mono n := next.mono
    let y : chartSections W J := z.val
    have hz : n.val.app (op W) (q.val.app (op W) y) = 0 :=
      LinearMap.mem_ker.mp z.property
    have hq : (cokernel.π m).val.app (op W) y = 0 :=
      nativeActualModuleMono_sectionInjective n (op W) (hz.trans ((n.val.app (op W)).hom.map_zero).symm)
    obtain ⟨x, hx⟩ :=
      @nativeActualModuleCokernel_sectionPreimage X Q J m (inferInstance : Mono m) (op W) y hq
    refine ⟨x, Subtype.ext ?_⟩
    change m.val.app (op W) x = y
    exact hx

def secondCokernelSectionsKernelEquiv (V : X.Opensᵒᵖ) :
    ((cokernel P.2.1.f).val.obj V : Type u) ≃ₗ[↑(X.ringCatSheaf.val.obj V)]
      LinearMap.ker ((P.nextDifferential next).val.app V).hom :=
  LinearEquiv.ofBijective _ (P.secondCokernelSectionsIntoKernel_bijective next V)

theorem secondCokernelSectionsKernelEquiv_val
    (V : X.Opensᵒᵖ) (z : (cokernel P.2.1.f).val.obj V) :
    (P.secondCokernelSectionsKernelEquiv next V z).val = P.2.2.f.val.app V z := rfl

#print axioms d₁_comp_nextDifferential_zero
#print axioms secondCokernelSectionsKernelEquiv
#print axioms secondCokernelSectionsKernelEquiv_val
end NativeActualModuleInjectiveCokernelColumn
end HigherReconstruction.D5ActualAffine
end
