import D5ActualModuleInjectiveFirstChoiceMap

/-! Different lifts of the identity between the same two actual first
injective presentations give the same section class modulo the target
quotient arrow. This leaf is the sheaf-arrow identity before evaluation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveFirstChoiceMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {E : X.Modules}
variable {P Q : NativeActualModuleInjectiveCokernelColumn E}

def differenceFactor (L M : NativeActualModuleInjectiveFirstChoiceMap P Q) :
    cokernel P.1.f ⟶ Q.1.J :=
  cokernel.desc P.1.f (L.hom - M.hom) (by
    rw [Preadditive.comp_sub, L.comm, M.comm, sub_self])

theorem differenceFactor_fac (L M : NativeActualModuleInjectiveFirstChoiceMap P Q) :
    cokernel.π P.1.f ≫ L.differenceFactor M = L.hom - M.hom :=
  cokernel.π_desc _ _ _

theorem quotientMap_sub (L M : NativeActualModuleInjectiveFirstChoiceMap P Q) :
    L.quotientMap - M.quotientMap = L.differenceFactor M ≫ cokernel.π Q.1.f := by
  apply (cancel_epi (cokernel.π P.1.f)).mp
  rw [Preadditive.comp_sub, L.quotientMap_fac, M.quotientMap_fac,
    Category.assoc, ← Preadditive.sub_comp]
  rw [← Category.assoc, L.differenceFactor_fac]

#print axioms NativeActualModuleInjectiveFirstChoiceMap.differenceFactor
#print axioms NativeActualModuleInjectiveFirstChoiceMap.differenceFactor_fac
#print axioms NativeActualModuleInjectiveFirstChoiceMap.quotientMap_sub
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveFirstChoiceMap
end
