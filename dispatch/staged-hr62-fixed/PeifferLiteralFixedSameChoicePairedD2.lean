import HigherReconstruction.PeifferLiteralNativeTaylorGammaCoefficientJoin

/-! Actual same-Choice scaled Hochschild coboundary, evaluated at the paired
literal ordinary fractions. The orbit equality is the hypothesis, not a path. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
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

theorem literalFixedSameChoicePairedD2 (i : A.Unmarked G) (j : B.Unmarked J)
    (φ : A₁ ≃ₐ[k] A₂) (hφ : i.corresponds j φ) :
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
  letI := PeifferBar.SemiLocal.dual (O k) Q.chart.dualFrame
  change L.change.transportEquiv '' i.read.line = j.read.line at hφ
  rw [i.read.change_sections i.read t₁ t₁, j.read.change_sections j.read t₂ t₂] at hφ
  obtain ⟨ε,f,he⟩ := (L.change.orbit_iff_equation g₁ g₂).mp hφ
  refine ⟨ε,f,he,?_⟩
  intro a b c n x
  let g := literalFixedNextDenom A φ
  let z₁ := literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
  let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
  let c₀ := L.change.centre.symm (ε : Subring.center Q.R)
  have hd :
      FixedPhi.d2 Q.chart.actions.left Q.chart.actions.right f a b c =
        (ε : Subring.center Q.R) • L.change.coeff.push3 g₁.val a b c - g₂.val a b c :=
    congrArg (fun g : A₂ → A₂ → A₂ → Omega k Q.R => g a b c) he.2
  have hs :
      (ε : Subring.center Q.R) • L.change.coeff.push3 g₁.val a b c =
        L.change.coeff.e (c₀ • g₁.val (φ.symm a) (φ.symm b) (φ.symm c)) := by
    change (ε : Subring.center Q.R) • L.change.coeff.e _ = L.change.coeff.e _
    simp only [L.change.ccomm,c₀,RingEquiv.apply_symm_apply]
  have hz : L.loc z₁ = z₂ := literalFixedActualFraction A B φ n x
  have hb : L.loc.symm z₂ = z₁ :=
    (congrArg L.loc.symm hz).symm.trans (L.loc.symm_apply_apply z₁)
  change Omega.unwrap (FixedPhi.d2 Q.chart.actions.left Q.chart.actions.right f a b c) z₂ =
    Omega.unwrap (c₀ • g₁.val (φ.symm a) (φ.symm b) (φ.symm c)) z₁ -
    Omega.unwrap (g₂.val a b c) z₂
  rw [hd,map_sub,LinearMap.sub_apply,hs,L.change_formula,hb]

#print axioms literalFixedSameChoicePairedD2
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
