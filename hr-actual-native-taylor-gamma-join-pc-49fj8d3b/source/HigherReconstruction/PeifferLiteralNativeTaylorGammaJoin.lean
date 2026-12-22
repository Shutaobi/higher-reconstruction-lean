import HigherReconstruction.PeifferLiteralNativeTaylorGammaOuter

/-! Join the verified projected relation and signed outer reads on the original balanced module. -/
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










private theorem moveGammaTerms {D : Type u} [AddCommGroup D] (m p q l r : D)
    (h : m + p - q = l - r) : m = l - p + q - r := by
  calc
    m = (m + p - q) - p + q := by abel
    _ = (l - r) - p + q := congrArg (fun d => d - p + q) h
    _ = l - p + q - r := by abel

/-- The raw suspended selected m₃ reads as the exact gamma on the
original balanced module, on actual degree zero basis inputs.
This is not a sign assertion about a differently unsuspended model. -/
theorem actual_native_raw_m₃_gamma (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    actualBalancedRead W (F (letter (T.M.m [a,b,c]))) =
      gamma (balanced W).act t.σ (fun p q => t.v p q) x y z := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  let t := actualPeifferTaylorChoice i
  let m := actualBalancedRead W (F (letter (T.M.m [a,b,c])))
  let p := t.v (x*y) z
  let q := t.v x (y*z)
  let l := (balanced W).act.L (t.σ x) (t.v y z)
  let r := (balanced W).act.R (t.σ z) (t.v x y)
  have outer := actual_choice_Taylor_outer i a b c ha hb hc
  have projected := actual_choice_Taylor_projected i a b c ha hb hc
  have h : m + p - q = l - r :=
    projected.trans (congrArg₂ (· - ·) outer.1 outer.2)
  exact moveGammaTerms m p q l r h

#print axioms actual_native_raw_m₃_gamma
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
