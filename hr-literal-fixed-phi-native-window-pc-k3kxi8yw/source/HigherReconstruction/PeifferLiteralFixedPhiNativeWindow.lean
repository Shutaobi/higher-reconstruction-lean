import HigherReconstruction.PeifferLiteralFixedPhiRelabelSquare
import HigherReconstruction.IWWindow
import HigherReconstruction.PeifferNegativeFirstWindow
import HigherReconstruction.PeifferOrdinaryOrbit

/-!
The selected original H⁻¹ label reads the exact transported normalized
gamma on the native full dual. Use the accepted same-phi square to read
that very value at an actual transported ordinary central fraction.
-/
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

local notation "A₁" => Corner.A (C R M) k
local notation "A₂" => Corner.A (C U N) k
local notation "W₁" => Corner.data (C R M) k

private abbrev nativeTarget {T P : Type u} [CommRing T] [Algebra k T]
    [IsLocalRing T] [IsNoetherianRing T] [IsDomain T]
    [IsAdicComplete (maximalIdeal T) T]
    [AddCommGroup P] [Module T P] [Module k P] [IsScalarTower k T P] [Module.Finite T P]
    (X : Order k T P) := Standard.target k X.locus.generator X.res

private def nativeGamma (s t : (balanced W₁).Choice) (x y z : A₁) :
    LinearMap.ker (balanced W₁).bd :=
  ⟨gamma (balanced W₁).act t.σ (fun a b => t.v a b) x y z,
    ((balanced W₁).representative s t).property.1 x y z⟩

variable {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}

private theorem native_phiSharp_selected_window (i : A.Unmarked G) (B : Order k U N)
    (φ : A₁ ≃ₐ[k] A₂) (s t : (balanced W₁).Choice) (a b c : A₂)
    (z : Principal k (nativeTarget B).R) :
    letI := A.active
    let P := nativeTarget A
    let Q := nativeTarget B
    let ξ := nativeGamma s t (φ.symm a) (φ.symm b) (φ.symm c)
    Omega.unwrap
      (FixedPhi.Ordinary.push (P.chart.intrinsic Q.chart φ).change
        (FixedPhi.Ordinary.pack3 ((i.read.coefficient s).cycle t).val) [a,b,c]) z =
      Omega.unwrap
        (i.read.e (((full W₁).windowEquiv (le_refl (-1)) (by decide : (-1 : ℤ) ≤ 0)).symm
          (windowHminus W₁ ξ))) ((P.chart.intrinsic Q.chart φ).loc.symm z) := by
  letI := A.active
  let P := nativeTarget A
  let Q := nativeTarget B
  let ξ := nativeGamma s t (φ.symm a) (φ.symm b) (φ.symm c)
  let j := (full W₁).windowEquiv (le_refl (-1)) (by decide : (-1 : ℤ) ≤ 0)
  have hminus : BarRead.negative W₁ ξ = j.symm (windowHminus W₁ ξ) :=
    (j.symm_apply_apply _).symm.trans
      (congrArg j.symm (BarRead.negative_to_first_window W₁ ξ))
  have read :
      ((i.read.coefficient s).cycle t).val (φ.symm a) (φ.symm b) (φ.symm c) =
        i.read.e (j.symm (windowHminus W₁ ξ)) :=
    ((i.read.coefficient s).cycle_formula t (φ.symm a) (φ.symm b) (φ.symm c)).trans
      (congrArg i.read.e hminus)
  exact (P.chart.phiSharp Q.chart φ
    (FixedPhi.Ordinary.pack3 ((i.read.coefficient s).cycle t).val) [a,b,c] z).trans
      (congrArg (fun u : Omega k P.R =>
        Omega.unwrap u ((P.chart.intrinsic Q.chart φ).loc.symm z)) read)

/-- Literal ordinary transported-fraction evaluation of the selected
nontrivial window class. No HH³ orbit or geometric identification is assumed. -/
theorem literal_phiSharp_selected_window_fraction (i : A.Unmarked G) (B : Order k U N)
    (φ : A₁ ≃ₐ[k] A₂) (s t : (balanced W₁).Choice) (a b c : A₂)
    (n : ℕ) (x : A₁) :
    letI := A.active
    let P := nativeTarget A
    let Q := nativeTarget B
    let ξ := nativeGamma s t (φ.symm a) (φ.symm b) (φ.symm c)
    let g := literalFixedNextDenom A φ
    let z₁ := literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
    let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
    Omega.unwrap
      (FixedPhi.Ordinary.push (P.chart.intrinsic Q.chart φ).change
        (FixedPhi.Ordinary.pack3 ((i.read.coefficient s).cycle t).val) [a,b,c]) z₂ =
      Omega.unwrap
        (i.read.e (((full W₁).windowEquiv (le_refl (-1)) (by decide : (-1 : ℤ) ≤ 0)).symm
          (windowHminus W₁ ξ))) z₁ := by
  letI := A.active
  let P := nativeTarget A
  let Q := nativeTarget B
  let ξ := nativeGamma s t (φ.symm a) (φ.symm b) (φ.symm c)
  let g := literalFixedNextDenom A φ
  let z₁ := literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
  let z₂ := literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
  let ℓ := (P.chart.intrinsic Q.chart φ).loc
  let j := (full W₁).windowEquiv (le_refl (-1)) (by decide : (-1 : ℤ) ≤ 0)
  have hforward : ℓ z₁ = z₂ := literalFixedActualFraction A B φ n x
  have hback : ℓ.symm z₂ = z₁ :=
    (congrArg ℓ.symm hforward).symm.trans (ℓ.symm_apply_apply z₁)
  exact (native_phiSharp_selected_window i B φ s t a b c z₂).trans
    (congrArg (Omega.unwrap (i.read.e (j.symm (windowHminus W₁ ξ)))) hback)

#print axioms literal_phiSharp_selected_window_fraction
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
