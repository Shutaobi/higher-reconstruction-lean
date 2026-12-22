import HigherReconstruction.PeifferLiteralTaylorBKSClassRead31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSWord31
import HigherReconstruction.PeifferLiteralNativeTaylorGammaCoefficientAll31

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










/-- Keep the actual signed raw degree −1 word as the witness prior to
applying periodic cohomology, not an arbitrarily chosen lift of a class. -/
def actualNativeBKSInput31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let W := W₁
    {q : W.piece 1 // W.d q.val = 0} := by
  letI := A.active
  let W := W₁
  let r := actualNativeBKSTernary31 i x y z
  have h : r ∈ W.piece 1 ∧ W.d r = 0 := actualNativeBKSTernary_closed31 i x y z
  exact ⟨⟨r,h.1⟩,h.2⟩

/-- Original signed ternary value in the chosen ω-coordinate, only after
applying the original word class quotient. -/
def actualNativeBKSCoefficient31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let P := Standard.target k A.locus.generator A.res
    Omega k P.R := by
  letI := A.active
  let W := W₁
  let q := actualNativeBKSInput31 i x y z
  exact literal_vacuum_value31 W i.read q.val q.property

theorem actualNativeBKSCoefficient_sameChoice31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let t := actualPeifferTaylorChoice i
    actualNativeBKSCoefficient31 i x y z = (TwoTerm.minimal (i.read.coefficient t) t).val x y z := by
  letI := A.active
  let W := W₁
  let t := actualPeifferTaylorChoice i
  let r := actualNativeRawTernary i x y z
  let q := actualNativeBKSInput31 i x y z
  change literal_vacuum_value31 W i.read q.val q.property =
    (TwoTerm.minimal (i.read.coefficient t) t).val x y z
  exact literal_vacuum_value_of_bks31 W i.read t x y z r q.val q.property
    (actualNativeBKSTernary_eq_neg31 i x y z) (actual_native_raw_gamma_all31 i x y z)

#print axioms actualNativeBKSCoefficient_sameChoice31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
