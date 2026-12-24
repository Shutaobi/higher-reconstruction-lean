import HigherReconstruction.D5GeoKernelCriterion

/-! The exact finite ordinary H0 is the quotient of the original finite
ordinary algebra. This generic theorem uses the same scalar and quotient
dictionaries as the existing First.kernel_full, before the actual
completed local ring is specialized. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HHPrimitive PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {k Λ T : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)
  [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [Module.Finite T Λ]

omit [Algebra k T] [IsScalarTower k T Λ] in
theorem ordinaryActualH0FiniteFromOwnQuotient85 :
    Module.Finite T W.words.fragment.H0 :=
  Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)

#print axioms ordinaryActualH0FiniteFromOwnQuotient85
end HigherReconstruction.D5Contact.Formal.Geometry.First
end
