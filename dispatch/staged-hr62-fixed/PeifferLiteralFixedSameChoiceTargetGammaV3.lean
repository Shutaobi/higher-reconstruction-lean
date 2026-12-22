import HigherReconstruction.PeifferLiteralFixedPhiNativeWindow
import HigherReconstruction.PeifferLiteralFixedSameChoiceTargetGammaCore

/-! The very same transported source window and the independently chosen
target native vacuum, evaluated at the actual paired fractions. The
conclusion retains its dependent target witness via NativeGammaResidualClaim. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open HHBarMap.DGSide Periodic PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 300000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 90000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R U M N : Type u} [Field k] [CommRing R] [CommRing U]
  [Algebra k R] [Algebra k U] [IsLocalRing R] [IsLocalRing U]
  [IsNoetherianRing R] [IsNoetherianRing U] [IsDomain R] [IsDomain U]
  [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal U) U]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module U N]
  [Module k M] [Module k N] [IsScalarTower k R M] [IsScalarTower k U N]
  [Module.Finite R M] [Module.Finite U N]
variable {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}
variable {B : Order k U N} [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}

local notation "A₁" => Corner.A (C R M) k
local notation "A₂" => Corner.A (C U N) k

-- Both endpoints are parameters of the existing equality, not new hypotheses.
private def nativeGammaEqLeft {α : Type u} {a b : α} (_ : a = b) : α := a
private def nativeGammaEqRight {α : Type u} {a b : α} (_ : a = b) : α := b
private theorem nativeGammaEqEndpoints {α : Type u} {a b : α} (h : a = b) :
    nativeGammaEqLeft h = nativeGammaEqRight h := h

theorem literalFixedSameChoiceTargetGamma (i : A.Unmarked G) (j : B.Unmarked J)
    (φ : A₁ ≃ₐ[k] A₂) (a b c : j.transfer.J)
    (ha : j.transfer.M.g a = -1) (hb : j.transfer.M.g b = -1) (hc : j.transfer.M.g c = -1)
    (n : ℕ) (x : A₁) :
    letI := A.active
    letI := B.active
    let Q := Standard.target k B.locus.generator B.res
    let t₁ := actualPeifferTaylorChoice i
    let t₂ := actualPeifferTaylorChoice j
    let Wt := Corner.data (C U N) k
    let T := j.transfer
    let F := (presentation Wt).taylorQ T.t
    let u := T.M.proj (Finsupp.single a 1)
    let v := T.M.proj (Finsupp.single b 1)
    let w := T.M.proj (Finsupp.single c 1)
    let g := literalFixedNextDenom A φ
    let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
    let hs := literal_phiSharp_selected_window_fraction i B φ t₁ t₁ u v w n x
    NativeGammaResidualClaim Wt j.read t₂ u v w (F (letter (T.M.m [a,b,c])))
      (fun μ : Omega k Q.R => Omega.unwrap μ z₂)
      (nativeGammaEqLeft hs) (nativeGammaEqRight hs) := by
  letI := A.active
  letI := B.active
  let Q := Standard.target k B.locus.generator B.res
  let t₁ := actualPeifferTaylorChoice i
  let t₂ := actualPeifferTaylorChoice j
  let Wt := Corner.data (C U N) k
  let T := j.transfer
  let F := (presentation Wt).taylorQ T.t
  let u := T.M.proj (Finsupp.single a 1)
  let v := T.M.proj (Finsupp.single b 1)
  let w := T.M.proj (Finsupp.single c 1)
  let g := literalFixedNextDenom A φ
  let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
  have ht : ActualVacuumCoefficientClaim Wt j.read t₂ u v w (F (letter (T.M.m [a,b,c]))) :=
    actual_native_raw_gamma_coefficient j a b c ha hb hc
  have hs := literal_phiSharp_selected_window_fraction i B φ t₁ t₁ u v w n x
  exact nativeGammaResidualClaim_of Wt j.read t₂ u v w (F (letter (T.M.m [a,b,c])))
    (fun μ : Omega k Q.R => Omega.unwrap μ z₂) _ _ (nativeGammaEqEndpoints hs) ht

#print axioms literalFixedSameChoiceTargetGamma
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
