import HigherReconstruction.PeifferLiteralFixedPhiNativeWindow
import HigherReconstruction.PeifferLiteralNativeTaylorGammaCoefficientJoin

/-! Compare the fixed-φ transported source representative and the independently
chosen target native ternary representative at the same actual paired fraction.
The conclusion is a readback, not an assertion that the difference vanishes. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open HHBarMap.DGSide Periodic PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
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
local notation "W₁" => Corner.data (C R M) k
local notation "W₂" => Corner.data (C U N) k

private def pairedGamma (t : (balanced W₁).Choice) (x y z : A₁) :
    LinearMap.ker (balanced W₁).bd :=
  ⟨gamma (balanced W₁).act t.σ (fun a b => t.v a b) x y z,
    ((balanced W₁).representative t t).property.1 x y z⟩

theorem literalFixedSameChoiceTargetGamma (i : A.Unmarked G) (j : B.Unmarked J)
    (φ : A₁ ≃ₐ[k] A₂) (a b c : j.transfer.J)
    (ha : j.transfer.M.g a = -1) (hb : j.transfer.M.g b = -1) (hc : j.transfer.M.g c = -1)
    (n : ℕ) (x : A₁) :
    letI := A.active
    letI := B.active
    let P := Standard.target k A.locus.generator A.res
    let Q := Standard.target k B.locus.generator B.res
    let t₁ := actualPeifferTaylorChoice i
    let t₂ := actualPeifferTaylorChoice j
    let T₂ := j.transfer
    let F₂ := (presentation W₂).taylorQ T₂.t
    let u := T₂.M.proj (Finsupp.single a 1)
    let v := T₂.M.proj (Finsupp.single b 1)
    let w := T₂.M.proj (Finsupp.single c 1)
    let ξ := pairedGamma t₁ (φ.symm u) (φ.symm v) (φ.symm w)
    let g := literalFixedNextDenom A φ
    let z₁ := literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
    let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
    let L := (full W₁).windowEquiv (le_refl (-1)) (by decide : (-1 : ℤ) ≤ 0)
    ∃ (q : W₂.piece 1) (hq : W₂.d q.val = 0),
      q.val = F₂ (letter (T₂.M.m [a,b,c])) ∧
      Omega.unwrap
        (FixedPhi.Ordinary.push (P.chart.intrinsic Q.chart φ).change
          (FixedPhi.Ordinary.pack3 ((i.read.coefficient t₁).cycle t₁).val) [u,v,w]) z₂ -
        Omega.unwrap (((j.read.coefficient t₂).cycle t₂).val u v w) z₂ =
      Omega.unwrap (i.read.e (L.symm (windowHminus W₁ ξ))) z₁ -
        Omega.unwrap (j.read.e (Periodic.cls (full W₂) (-1) (BarRead.word W₂ (actualVacuumCycle W₂ q hq)))) z₂ := by
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  let t₁ := actualPeifferTaylorChoice i
  let t₂ := actualPeifferTaylorChoice j
  let T₂ := j.transfer
  let u := T₂.M.proj (Finsupp.single a 1)
  let v := T₂.M.proj (Finsupp.single b 1)
  let w := T₂.M.proj (Finsupp.single c 1)
  let ξ := pairedGamma t₁ (φ.symm u) (φ.symm v) (φ.symm w)
  let g := literalFixedNextDenom A φ
  let z₁ := literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
  let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
  let L := (full W₁).windowEquiv (le_refl (-1)) (by decide : (-1 : ℤ) ≤ 0)
  have hs :
      Omega.unwrap
        (FixedPhi.Ordinary.push (P.chart.intrinsic Q.chart φ).change
          (FixedPhi.Ordinary.pack3 ((i.read.coefficient t₁).cycle t₁).val) [u,v,w]) z₂ =
        Omega.unwrap (i.read.e (L.symm (windowHminus W₁ ξ))) z₁ :=
    literal_phiSharp_selected_window_fraction i B φ t₁ t₁ u v w n x
  obtain ⟨q,hq,hval,hc₂⟩ := actual_native_raw_gamma_coefficient j a b c ha hb hc
  have ht := congrArg (fun μ : Omega k Q.R => Omega.unwrap μ z₂) hc₂
  exact ⟨q,hq,hval,congrArg₂ (fun r s => r - s) hs ht⟩

#print axioms literalFixedSameChoiceTargetGamma
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
