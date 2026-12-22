import HigherReconstruction.PeifferLiteralFixedSameChoiceD2Eval
import HigherReconstruction.PeifferLiteralFixedSameChoiceD2Equation
import HigherReconstruction.PeifferLiteralFixedPhiRelabelSquare

/-! Wire the separately checked orbit witness and the paired-point readback
to the two actual marked fractions. No lift/path is postulated. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 300000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 95000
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

theorem literalFixedSameChoicePairedD2 (i : A.Unmarked G) (j : B.Unmarked J)
    (φ : A₁ ≃ₐ[k] A₂)
    (hφ : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.corresponds i j φ) :
    letI := A.active
    letI := B.active
    let P := Standard.target k A.locus.generator A.res
    let Q := Standard.target k B.locus.generator B.res
    let L := P.chart.intrinsic Q.chart φ
    let t₁ := actualPeifferTaylorChoice i
    let t₂ := actualPeifferTaylorChoice j
    let g₁ := (i.read.coefficient t₁).cycle t₁
    let g₂ := (j.read.coefficient t₂).cycle t₂
    ∃ (ε : (Subring.center Q.R)ˣ) (f : A₂ → A₂ → Omega k Q.R),
      L.change.Equation g₁ g₂ ε f ∧
      ∀ (a b c : A₂) (n : ℕ) (x : A₁),
        let g := literalFixedNextDenom A φ
        let z₁ := literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
        let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
        let c₀ := L.change.centre.symm (ε : Subring.center Q.R)
        Omega.unwrap (FixedPhi.d2 Q.chart.actions.left Q.chart.actions.right f a b c) z₂ =
          Omega.unwrap (c₀ • g₁.val (φ.symm a) (φ.symm b) (φ.symm c)) z₁ -
          Omega.unwrap (g₂.val a b c) z₂ := by
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  let L := P.chart.intrinsic Q.chart φ
  let t₁ := actualPeifferTaylorChoice i
  let t₂ := actualPeifferTaylorChoice j
  let g₁ := (i.read.coefficient t₁).cycle t₁
  let g₂ := (j.read.coefficient t₂).cycle t₂
  obtain ⟨ε,f,he⟩ := literalFixedSameChoiceD2Equation i j φ hφ
  refine ⟨ε,f,he,?_⟩
  intro a b c n x
  let g := literalFixedNextDenom A φ
  let z₁ := literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
  let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
  have hz : L.loc z₁ = z₂ := literalFixedActualFraction A B φ n x
  exact L.pairedD2_eval g₁ g₂ ε f he a b c z₁ z₂ hz

#print axioms literalFixedSameChoicePairedD2
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
