import D5ActualModuleInjectiveCokernelColumn
import D5ActualModuleCokernelSectionPreimage
import D5ActualModuleMonoSectionInjectivity

/-! On each actual open, sections of the first literal cokernel identify
with the kernel of the actual next differential of the injective column.
Only this low-stage ordinary kernel is represented. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E : X.Modules}

namespace NativeActualModuleInjectiveCokernelColumn

variable (P : NativeActualModuleInjectiveCokernelColumn E)

theorem firstCokernel_comp_d₁_zero : P.2.1.f ≫ P.d₁ = 0 := by
  change P.2.1.f ≫ (cokernel.π P.2.1.f ≫ P.2.2.f) = 0
  rw [← Category.assoc, cokernel.condition, zero_comp]

def firstCokernelSectionsIntoKernel (V : X.Opensᵒᵖ) :
    ((cokernel P.1.f).val.obj V : Type u) →ₗ[↑(X.ringCatSheaf.val.obj V)]
      LinearMap.ker (P.d₁.val.app V).hom :=
  LinearMap.codRestrict (LinearMap.ker (P.d₁.val.app V).hom) (P.2.1.f.val.app V).hom
    (fun z => LinearMap.mem_ker.mpr (congrArg
      (fun f : cokernel P.1.f ⟶ P.2.2.J => f.val.app V z) P.firstCokernel_comp_d₁_zero))

theorem firstCokernelSectionsIntoKernel_bijective (V : X.Opensᵒᵖ) :
    Function.Bijective (P.firstCokernelSectionsIntoKernel V) := by
  constructor
  · intro x y e
    exact nativeActualModuleMono_sectionInjective P.2.1.f V (congrArg Subtype.val e)
  · rcases V with ⟨W⟩
    intro z
    let Q : X.Modules := cokernel P.1.f
    let J : X.Modules := P.2.1.J
    let m : Q ⟶ J := P.2.1.f
    letI : Mono m := P.2.1.mono
    let q : J ⟶ cokernel m := cokernel.π m
    let n : cokernel m ⟶ P.2.2.J := P.2.2.f
    letI : Mono n := P.2.2.mono
    let y : chartSections W J := z.val
    have hz : n.val.app (op W) (q.val.app (op W) y) = 0 :=
      LinearMap.mem_ker.mp z.property
    have hq : (cokernel.π m).val.app (op W) y = 0 :=
      nativeActualModuleMono_sectionInjective n (op W) (hz.trans ((n.val.app (op W)).hom.map_zero).symm)
    have lift : ∃ x : chartSections W Q, m.val.app (op W) x = y :=
      @nativeActualModuleCokernel_sectionPreimage X Q J m (inferInstance : Mono m) (op W) y hq
    obtain ⟨x,hx⟩ := lift
    refine ⟨x, Subtype.ext ?_⟩
    change m.val.app (op W) x = y
    exact hx

def firstCokernelSectionsKernelEquiv (V : X.Opensᵒᵖ) :
    ((cokernel P.1.f).val.obj V : Type u) ≃ₗ[↑(X.ringCatSheaf.val.obj V)]
      LinearMap.ker (P.d₁.val.app V).hom :=
  LinearEquiv.ofBijective _ (P.firstCokernelSectionsIntoKernel_bijective V)

#print axioms firstCokernelSectionsIntoKernel
#print axioms firstCokernelSectionsKernelEquiv
end NativeActualModuleInjectiveCokernelColumn
end HigherReconstruction.D5ActualAffine
end
