import HigherReconstruction.PeifferLiteralFixedPhiEquationNeg31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSCocycle31
import HigherReconstruction.PeifferLiteralFixedSameChoiceD2Equation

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

/-- One ε and one raw γ-correcting binary cochain serve both presentations:
the genuinely evaluated original signed m₃ has the negated binary cochain.
All three correction slots and the ordinary isomorphism φ stay fixed. -/
theorem literalActualBKS_sameChoiceD2_sameUnit31
    (i : A.Unmarked G) (j : B.Unmarked J) (φ : A₁ ≃ₐ[k] A₂)
    (hφ : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.corresponds i j φ) :
    letI := A.active
    letI := B.active
    let P := Standard.target k A.locus.generator A.res
    let Q := Standard.target k B.locus.generator B.res
    let T := (P.chart.intrinsic Q.chart φ).change
    let s := actualPeifferTaylorChoice i
    let t := actualPeifferTaylorChoice j
    ∃ (ε : (Subring.center Q.R)ˣ) (f : A₂ → A₂ → Omega k Q.R),
      T.Equation ((i.read.coefficient s).cycle s) ((j.read.coefficient t).cycle t) ε f ∧
      T.Equation (actualNativeBKSCocycle31 i) (actualNativeBKSCocycle31 j) ε
        (fun a b => -f a b) := by
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  let T := (P.chart.intrinsic Q.chart φ).change
  let s := actualPeifferTaylorChoice i
  let t := actualPeifferTaylorChoice j
  obtain ⟨ε,f,hf⟩ := literalFixedSameChoiceD2Equation i j φ hφ
  refine ⟨ε,f,hf,?_⟩
  rw [actualNativeBKSCocycle_sameChoice31 i, actualNativeBKSCocycle_sameChoice31 j]
  exact T.literalEquation_neg_sameUnit31 ((i.read.coefficient s).cycle s)
    ((j.read.coefficient t).cycle t) ε f hf

#print axioms literalActualBKS_sameChoiceD2_sameUnit31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
