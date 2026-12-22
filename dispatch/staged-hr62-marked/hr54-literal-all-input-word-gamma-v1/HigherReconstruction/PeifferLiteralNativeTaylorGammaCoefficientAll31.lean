import HigherReconstruction.PeifferLiteralNativeTaylorGammaBalancedAll31

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k










section Coefficient
variable {Λ : Type u} [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Pack k W.words.fragment.H0} (p : Represents W P)

/-- Read the genuine class of the same closed degree −1 word;
the equality is in the real balanced quotient for that word. -/
theorem literal_vacuum_coefficient_of_balanced31
    (t : (balanced W).Choice) (x y z : W.words.fragment.H0)
    (q : W.piece 1) (hq : W.d q.val = 0)
    (hread : actualBalancedRead W q.val = ((balanced W).representative t t).val x y z) :
    ActualVacuumCoefficientClaim W p t x y z q.val := by
  let v := actualVacuumCycle W q hq
  have hv := actualVacuumCycle_exact W q hq
  have hk : (⟨((balanced W).representative t t).val x y z,
      ((balanced W).representative t t).property.1 x y z⟩ :
      LinearMap.ker (balanced W).bd) = W.words.fragment.projectCycles v :=
    Subtype.ext (hv.2.1.trans hread).symm
  refine ⟨q,hq,rfl,?_⟩
  calc
    ((p.coefficient t).cycle t).val x y z =
      (p.coefficient t).e ⟨((balanced W).representative t t).val x y z,
        ((balanced W).representative t t).property.1 x y z⟩ :=
      (p.coefficient t).cycle_formula t x y z
    _ = p.e (BarRead.negative W (W.words.fragment.projectCycles v)) :=
      congrArg (p.coefficient t).e hk
    _ = _ := congrArg p.e hv.2.2
end Coefficient

/-- The source comparison on all of the original H⁰, using exactly the
Choice extracted from this Taylor arrow and the original H⁻¹ coefficient. -/
theorem actual_native_raw_gamma_all31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let W := W₁
    let t := actualPeifferTaylorChoice i
    ActualVacuumCoefficientClaim W i.read t x y z (actualNativeRawTernary i x y z) := by
  letI := A.active
  let W := W₁
  let t := actualPeifferTaylorChoice i
  let r := actualNativeRawTernary i x y z
  have h : r ∈ W.piece 1 ⊓ LinearMap.ker W.d :=
    actualNativeRawTernary_closed i x y z
  have hm : r ∈ W.piece 1 ∧ r ∈ LinearMap.ker W.d := h
  let q : W.piece 1 := ⟨r,hm.1⟩
  have hq : W.d q.val = 0 := hm.2
  exact literal_vacuum_coefficient_of_balanced31 W i.read t x y z q hq
    (actualNativeRawTernary_balanced31 i x y z)

#print axioms literal_vacuum_coefficient_of_balanced31
#print axioms actual_native_raw_gamma_all31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
