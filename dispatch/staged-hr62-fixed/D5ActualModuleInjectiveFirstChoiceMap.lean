import D5ActualModuleInjectiveCokernelColumn

/-! Compare two literal first injective presentations of the same module
sheaf over the identity of the coefficient sheaf. This is the ordinary
initial arrow used for independence of the degree-one comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {E : X.Modules}

structure NativeActualModuleInjectiveFirstChoiceMap
    (P Q : NativeActualModuleInjectiveCokernelColumn E) where
  hom : P.1.J ⟶ Q.1.J
  comm : P.1.f ≫ hom = Q.1.f

namespace NativeActualModuleInjectiveFirstChoiceMap
variable {P Q : NativeActualModuleInjectiveCokernelColumn E}

def choose (P Q : NativeActualModuleInjectiveCokernelColumn E) :
    NativeActualModuleInjectiveFirstChoiceMap P Q := by
  letI : Injective Q.1.J := Q.1.injective
  letI : Mono P.1.f := P.1.mono
  exact ⟨Injective.factorThru Q.1.f P.1.f, Injective.comp_factorThru Q.1.f P.1.f⟩

def quotientMap (L : NativeActualModuleInjectiveFirstChoiceMap P Q) :
    cokernel P.1.f ⟶ cokernel Q.1.f :=
  cokernel.desc P.1.f (L.hom ≫ cokernel.π Q.1.f) (by
    rw [← Category.assoc, L.comm, cokernel.condition])

theorem quotientMap_fac (L : NativeActualModuleInjectiveFirstChoiceMap P Q) :
    cokernel.π P.1.f ≫ L.quotientMap = L.hom ≫ cokernel.π Q.1.f :=
  cokernel.π_desc _ _ _

#print axioms NativeActualModuleInjectiveFirstChoiceMap.choose
#print axioms NativeActualModuleInjectiveFirstChoiceMap.quotientMap
#print axioms NativeActualModuleInjectiveFirstChoiceMap.quotientMap_fac
end NativeActualModuleInjectiveFirstChoiceMap
end HigherReconstruction.D5ActualAffine
end
