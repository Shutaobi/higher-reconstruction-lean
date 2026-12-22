import HigherReconstruction.OddRoofSmithGauge
import HigherReconstruction.OddRoofDiscContact
/-! A sufficient replacement for full all-graph GL naturality: for the
actual normalized potential, compare the transferred finite core to
the given normalized graph via Smith Cor. 3.10. Only the two parity
squares and the one-vertex generator formula on the target side
are used. No graph family is postulated natural. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

open LinearRoof
variable (P : Palette k I) (R : Palette k J)
  (N : Graph.Network P) (Y : Graph.Network R) (Z : Graph.Network P)
  {F : List (E P) → Letters k (E R)} {M : ℤ}

theorem replace_finite (smith : SmithMark.Corollary310 P)
    (large : 3*((Fintype.card I:ℤ)+1) < M)
    {h : MvPowerSeries J k} (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (y : Y.HKR₁ h) (z : Z.HKR₁ (normalized L h)) (zs : ParitySquare P Z)
    (mc : MC P .even M (finitePoint P R Y L)) :
    Joined P .even M (finitePoint P R Y L) (evenPoint P Z) := by
  have h₃' := normalized_order L h₃
  have h₂ : normalized L h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 :=
    Ideal.pow_le_pow_right (by decide : 2 ≤ 3) h₃'
  have start : MC P .even M (lift false P.g P.g 1 (transformed L P R Y) - (raw P .even).m) := by
    rw [raw,dg₀_m]
    exact mc
  have endpt := SmithMark.from_same_disc P (j:=.even) smith (by decide) large
    (transformed_nil L P R Y) (show Z.m [] = 0 from Graph.vanish _ (w:=[]) (by simp))
    (transformed_super L P R Y mc) (Z.super zs) h₂
    (adjusted_potential L P R Y h₃ y) (Z.potentials h₃' z).2 start
  rw [raw,dg₀_m] at endpt
  exact endpt

theorem substituted (smith : SmithMark.Corollary310 P)
    (large : 3*((Fintype.card I:ℤ)+1) < M)
    {h : MvPowerSeries J k} (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (y : Y.HKR₁ h) (z : Z.HKR₁ (normalized L h)) (zs : ParitySquare P Z)
    (base : Joined P .even M (evenPoint P N) (finitePoint P R Y L)) :
    Joined P .even M (evenPoint P N) (evenPoint P Z) := by
  have br := replace_finite L P R Y Z smith large h₃ y z zs base.2.1
  exact ⟨base.1,br.2.1,Relation.EqvGen.trans _ _ _ base.2.2 br.2.2⟩

theorem direct_substituted (smith : SmithMark.Corollary310 P)
    (a : Unary.Taylor.Input P.evenFrame R.evenFrame F (operations P N false) (operations R Y false))
    (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N)
    {h : MvPowerSeries J k} (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (y : Y.HKR₁ h) (z : Z.HKR₁ (normalized a.even.toStrict h)) (zs : ParitySquare P Z) :
    Joined P .even M (evenPoint P N) (evenPoint P Z) :=
  substituted a.even.toStrict P R N Y Z smith large h₃ y z zs
    (direct_component P R N Y a strict large s)

theorem signed_substituted (smith : SmithMark.Corollary310 P)
    (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
    (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)
    (dr : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N)
    {h : MvPowerSeries J k} (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (y : Y.HKR₁ h)
    (z : Z.HKR₁ (((lambda a.odd.toStrict)⁻¹^2).val • DiscChart.changeVars (oddGL a.odd.toStrict) h))
    (zs : ParitySquare P Z) :
    Joined P .even M (evenPoint P N) (evenPoint P Z) := by
  rw [← signed_substitution] at z
  exact substituted (downstairs a.odd.toStrict) P R N Y Z smith large h₃ y z zs
    (signed_component P R N Y a strict dr large s)

#print axioms replace_finite
#print axioms substituted
#print axioms direct_substituted
#print axioms signed_substituted
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
