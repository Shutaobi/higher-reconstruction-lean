import HigherReconstruction.PeifferLiteralBKSExactPairedRead31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSFixedPhiSameUnit31
import HigherReconstruction.PeifferLiteralFixedPhiRelabelSquare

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

/-- Actual original fraction charts evaluate the very same γ and signed
native m₃ with one central unit and the signed version of the same binary
cochain. In particular no per-point sign or unit is chosen. -/
theorem literalActualBKS_sameChoicePairedD2_31
    (i : A.Unmarked G) (j : B.Unmarked J) (φ : A₁ ≃ₐ[k] A₂)
    (hφ : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.corresponds i j φ) :
    letI := A.active
    letI := B.active
    let P := Standard.target k A.locus.generator A.res
    let Q := Standard.target k B.locus.generator B.res
    let L := P.chart.intrinsic Q.chart φ
    let s := actualPeifferTaylorChoice i
    let t := actualPeifferTaylorChoice j
    let denom := literalFixedNextDenom A φ
    let z₁ (n : ℕ) (x : A₁) :=
      literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
    let z₂ (n : ℕ) (x : A₁) :=
      literalE B denom (literalFixedNextRadical A B φ) (literalOrdinaryFraction B denom n (φ x))
    ∃ (ε : (Subring.center Q.R)ˣ) (f : A₂ → A₂ → Omega k Q.R),
      L.change.Equation ((i.read.coefficient s).cycle s) ((j.read.coefficient t).cycle t) ε f ∧
      L.change.Equation (actualNativeBKSCocycle31 i) (actualNativeBKSCocycle31 j) ε (fun a b => -f a b) ∧
      ∀ (a b c : A₂) (n : ℕ) (x : A₁),
        L.NativeSameChoiceD2At (actualNativeBKSCocycle31 i) (actualNativeBKSCocycle31 j)
          ε (fun a b => -f a b) a b c (z₁ n x) (z₂ n x) := by
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  let L := P.chart.intrinsic Q.chart φ
  let denom := literalFixedNextDenom A φ
  let z₁ (n : ℕ) (x : A₁) :=
    literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
  let z₂ (n : ℕ) (x : A₁) :=
    literalE B denom (literalFixedNextRadical A B φ) (literalOrdinaryFraction B denom n (φ x))
  obtain ⟨ε,f,hraw,hsigned⟩ := literalActualBKS_sameChoiceD2_sameUnit31 i j φ hφ
  refine ⟨ε,f,hraw,hsigned,?_⟩
  exact L.literalSignedBKS_pairedD2_ofSameEquation31
    (actualNativeBKSCocycle31 i) (actualNativeBKSCocycle31 j) ε (fun a b => -f a b)
    hsigned z₁ z₂ (fun n x => literalFixedActualFraction A B φ n x)

#print axioms literalActualBKS_sameChoicePairedD2_31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
