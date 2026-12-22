import HigherReconstruction.PeifferKnorrerRebase
import HigherReconstruction.DiagonalKnorrerSplitIterate

/-! # Actual stabilization is on the original equations in their original charts -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar
open BRTV.Hyperbolic
universe u
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 275000
set_option maxRecDepth 6500

abbrev padLeft := Fintype.card (F.pairIndex M) - Fintype.card (E.pairIndex M)
abbrev padRight := Fintype.card (E.pairIndex M) - Fintype.card (F.pairIndex M)

theorem original_stable (roots : HHPrimitive.Block.RootCondition k)
    (odd : (E.split M).o.isSome = (F.split M).o.isSome) (c : E.ResidualContact F M) :
    (E.padLeft F M = 0 ∨ E.padRight F M = 0) ∧
      Nonempty (rings E.F (E.padLeft F M) ≃ₐ[k] rings F.F (E.padRight F M)) := by
  let a := E.split M
  let b := F.split M
  let m := E.padLeft F M
  let n := E.padRight F M
  change (m = 0 ∨ n = 0) ∧ Nonempty (rings E.F m ≃ₐ[k] rings F.F n)
  have z : m = 0 ∨ n = 0 := by dsimp [m,n,padLeft,padRight]; omega
  have p : Fintype.card (Split.Pairs (E.pairIndex M) m) =
      Fintype.card (Split.Pairs (F.pairIndex M) n) := by
    rw [Split.pairs_card,Split.pairs_card]
    have aux (j l : ℕ) : j + (l-j) = l + (j-l) := by omega
    exact aux (Fintype.card (E.pairIndex M)) (Fintype.card (F.pairIndex M))
  have c₀ : Contact a.h b.h := a.residual_contact.trans
    (c.trans b.residual_contact.symm)
  have h := ((a.iterate_h m).symm.trans (c₀.trans (b.iterate_h n)))
  have t := (a.iterate m).extend_contact (b.iterate n) roots
    ((a.iterate_o m).trans (odd.trans (b.iterate_o n).symm)) h p
  rw [a.iterate_potential,b.iterate_potential] at t
  obtain ⟨q⟩ := t.quotient
  obtain ⟨e⟩ := rebaseIter_ring (E.move M) E.F m
  obtain ⟨f⟩ := rebaseIter_ring (F.move M) F.F n
  rw [E.moved M] at e
  rw [F.moved M] at f
  exact ⟨z,⟨(e.trans q).trans f.symm⟩⟩

open PointRecovery.Morita BRTV

/-- The reverse Knörrer functor uses the *actual* stable isomorphism
from `original_stable`, not a second arbitrary identification of the
original hypersurfaces. The named BRTV input is a choice of model on
the single common stabilized quotient for that isomorphism. -/
theorem full_of_profile
    (roots : HHPrimitive.Block.RootCondition k)
    (odd : (E.split M).o.isSome = (F.split M).o.isSome) (c : E.ResidualContact F M)
    {X : Singularity k R} {Y : Singularity k S}
    (P : PerfModel X.model) (Q : PerfModel Y.model)
    (period : Periodicity k)
    (L : Orlov (Fibre.ofEquiv E.coords) X (ordinary E.F))
    (N : Orlov (Fibre.ofEquiv F.coords) Y (ordinary F.F))
    (common : ∀ e : rings E.F (E.padLeft F M) ≃ₐ[k] rings F.F (E.padRight F M), Common e) :
    Nonempty (OnPerfect X.model Y.model) := by
  obtain ⟨_,⟨e⟩⟩ := E.original_stable F M roots odd c
  exact ⟨BRTV.Hyperbolic.full period E.nz F.nz E.sing F.sing (common e) L N P Q⟩

open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe v w z
variable [IsLocalRing R] [IsLocalRing S] {X : Singularity k R} {Y : Singularity k S}
  {K : Type v} [Field K] [CharZero K] {A : Type w} {B : Type z} [Field A] [Field B]
  {T : Palette K ((E.split M).normalized.residual)}
  {S' : Palette K ((F.split M).normalized.residual)}
  (D : Family A T) (G : Family B S') {o : Labels (E.split M).normalized.residual} {W : ℕ}

theorem stable_signed_of_read
    (ext : Universal k K) (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (s : D.A4) (t : G.A4) (cos : Graph.COS41.{v,max v u} K)
    (Q : PolyComparison.Comparison T o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card (E.split M).normalized.residual:ℤ)+1) < (W:ℤ))
    (dr : (E.split M).normalized.o.isSome = true →
      DRComponentInput K (E.split M).normalized.residual)
    (read : E.EndpointReads F M D G Q)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : k, a*a = -1)
    (U : Singularity.Comparison (E.split M) (E.chart M) X)
    (V : Singularity.Comparison (F.split M) (F.chart M) Y)
    (H : Hoch.Standard.{u,u} k) (p : OnPerfect X.supported Y.supported)
    (roots : HHPrimitive.Block.RootCondition k) :
    (E.padLeft F M = 0 ∨ E.padRight F M = 0) ∧
      Nonempty (rings E.F (E.padLeft F M) ≃ₐ[k] rings F.F (E.padRight F M)) := by
  obtain ⟨_, odd, c⟩ :=
    E.profile_signed_of_read F M D G ext ch nul ex step cmp s t cos Q inj large dr read sq U V H p
  exact E.original_stable F M roots odd c

#print axioms stable_signed_of_read
#print axioms full_of_profile
#print axioms original_stable
end HigherReconstruction.ResidueDual.Node.Chart.Equation

