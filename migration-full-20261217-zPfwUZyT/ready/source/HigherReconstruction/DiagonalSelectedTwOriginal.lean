import HigherReconstruction.DiagonalSelectedTwCycle

/-! Theorem 2.1 and the stable contact version on the original equations.
Use the ordinary, single-series Morse lemma only on each input. All
comparisons between the two presentations are made below, including
the translation between the two normalizations of a residual series. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic
open PointRecovery.Morita HHPrimitive
universe u
variable {k I J R S : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 8100

def OriginalProfile : Prop :=
  E.ResidualContact F M ∧
    (E.split M).quadraticCount % 2 = (F.split M).quadraticCount % 2

omit [CharZero k] in
theorem split_nz : (E.split M).potential ≠ 0 := by
  rw [← E.moved M]
  intro h
  exact E.nz ((E.move M).injective (h.trans (map_zero (E.move M)).symm))

theorem profile_iff :
    E.OriginalProfile F M ↔ (E.split M).SameProfile (F.split M) := by
  have a := (E.split M).residual_contact
  have b := (F.split M).residual_contact
  exact ⟨fun p => ⟨a.trans (Contact.trans p.1 b.symm),p.2⟩,
    fun p => ⟨a.symm.trans (p.1.trans b),p.2⟩⟩

def StableContact : Prop := ∃ m n : ℕ, Contact (iterate E.F m) (iterate F.F n)

def StableIsomorphism : Prop :=
  ∃ m n : ℕ, Nonempty (rings E.F m ≃ₐ[k] rings F.F n)

omit [CharZero k] [DecidableEq I] [DecidableEq J] in
/-- Contact at possibly different stabilization levels always forces
the difference in the number of pairs. In particular if both equations
have been padded, there is still a canonical smaller side. -/
theorem stable_balance {m n : ℕ} (c : Contact (iterate E.F m) (iterate F.F n)) :
    Fintype.card I + 2*m = Fintype.card J + 2*n := by
  have q := Split.Tangent.size c
  rwa [extra_card,extra_card] at q

/-- The precise smaller-side statement for the original, non-normalized equations. -/
def MinimalContact : Prop :=
  (0 < E.padLeft F M ↔ Fintype.card I < Fintype.card J) ∧
  (0 < E.padRight F M ↔ Fintype.card J < Fintype.card I) ∧
  Contact (iterate E.F (E.padLeft F M)) (iterate F.F (E.padRight F M))

theorem exact_minimal (roots : Block.RootCondition k) (p : E.OriginalProfile F M) :
    E.MinimalContact F M := by
  let d := E.split M
  let e := F.split M
  have h := (E.profile_iff F M).mp p
  obtain ⟨_,l,r,_⟩ := d.profile_dimensions e h
  have odd := (d.parity_iff e).mp p.2
  exact ⟨l,r,(E.original_stable_contact F M roots odd p.1).2⟩

/-- When the stable comparison adds redundant pairs on both sides,
the original contact profile forces exactly the coordinate-minimal
padding, independently of how the original comparison was supplied. -/
theorem cancellation_counts {m n : ℕ} (p : E.OriginalProfile F M)
    (c : Contact (iterate E.F m) (iterate F.F n)) :
    m = E.padLeft F M + min m n ∧ n = E.padRight F M + min m n := by
  obtain ⟨_,_,_,q⟩ :=
    (E.split M).profile_dimensions (F.split M) ((E.profile_iff F M).mp p)
  have h := E.stable_balance F c
  have cancellation (i j a b : ℕ)
      (c₁ : i + 2*(b-a) = j + 2*(a-b))
      (c₂ : i + 2*m = j + 2*n) :
      m = b-a + min m n ∧ n = a-b + min m n := by omega
  exact cancellation _ _ _ _ q h

theorem fixed_three [IsDomain R] [IsDomain S]
    (d : PrimeGrowth.Three R) (d' : PrimeGrowth.Three S)
    (roots : Block.RootCondition k) (p : E.OriginalProfile F M) :
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) := by
  let a := E.split M
  let b := F.split M
  have par := (a.parity_iff b).mp p.2
  have c := ((E.profile_iff F M).mp p).1
  have equal := a.pair_count b (E.chart M) (F.chart M) d d' roots par c
  have g := (E.split_contact M).trans
    ((a.extend_contact b roots par c equal).trans (F.split_contact M).symm)
  obtain ⟨q⟩ := g.quotient
  exact ⟨g,⟨(E.coords.trans q).trans F.coords.symm⟩⟩

#print axioms split_nz
#print axioms profile_iff
#print axioms stable_balance
#print axioms exact_minimal
#print axioms cancellation_counts
#print axioms fixed_three

variable [IsLocalRing R] [IsLocalRing S] {Z : Singularity k R} {Z' : Singularity k S}

include M in
omit [CharZero k] in
/-- A stable isomorphism may add any number of pairs on both sides. No
comparison over the original field, nor a contact invariant, precedes it. -/
theorem full_after_rebase (src : Split.BRTVon Z) (src' : Split.BRTVon Z')
    (charts : Split.GeometricAt k) (kn : Periodicity k)
    (s : E.StableIsomorphism F) : Nonempty (OnPerfect Z'.model Z.model) := by
  obtain ⟨m,n,⟨z⟩⟩ := s
  obtain ⟨x⟩ := rebaseIter_ring (E.move M) E.F m
  obtain ⟨y⟩ := rebaseIter_ring (F.move M) F.F n
  rw [E.moved M] at x
  rw [F.moved M] at y
  exact (E.split M).full_on (F.split M) (E.chart M) (F.chart M) src src'
    (E.split_nz M) (F.split_nz M) charts kn ((x.symm.trans z).trans y)

#print axioms full_after_rebase
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I']
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8500


open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open scoped Classical

variable {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

open ResidueDual.Node.Chart (Equation Morse)

/-- Stable contact on original equations. Cancelling common pairs, even
from an arbitrary stable ring isomorphism, is a consequence of going
around the whole cycle rather than a hypothesis on the original rings.
The last conclusion is the dimension-three domain application without
a hypothesis that the reduced minimal models are related over k. -/
theorem original_conditions
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (al : Crossing.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual) (width (E.split M).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    let c₁ := Nonempty (OnPerfect Z'.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.StableContact F
    let c₄ := E.StableIsomorphism F
    let c₅ := Nonempty (OnPerfect Z'.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₅) ∧ (c₅ ↔ c₁) ∧
      (c₄ → E.MinimalContact F M) ∧
      (∀ m n, Contact (Hyperbolic.iterate E.F m) (Hyperbolic.iterate F.F n) →
        m = E.padLeft F M + min m n ∧ n = E.padRight F M + min m n) ∧
      (c₁ → Fintype.card I = Fintype.card I' → Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) ∧
      (c₁ → ∀ [IsDomain R] [IsDomain R'], PrimeGrowth.Three R → PrimeGrowth.Three R' →
        Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) := by
  let a := E.split M
  let b := F.split M
  have v := a.four_conditions b (E.chart M) (F.chart M) src src'
    (E.split_nz M) (F.split_nz M) s t roots geoBase kn lh up mixed emb charts
    unit adj perf modules sq G μ scalar cf ex al cmp cos dr dr' ch nul
  have f := v.1.trans (E.profile_iff F M).symm
  have g : E.OriginalProfile F M → E.StableContact F := fun p =>
    ⟨E.padLeft F M,E.padRight F M,(E.exact_minimal F M roots p).2.2⟩
  have j : E.StableContact F → E.StableIsomorphism F := by
    rintro ⟨m,n,u⟩
    exact ⟨m,n,u.quotient⟩
  have r := E.full_after_rebase F M src src' geoBase kn
  have w := v.2.2.2.1
  have fromRing : E.StableIsomorphism F → E.OriginalProfile F M :=
    fun x => f.mp (w.mp (r x))
  refine ⟨f,⟨g,fun x => fromRing (j x)⟩,⟨j,fun x => g (fromRing x)⟩,
    ⟨r,fun x => j (g (f.mp (w.mp x)))⟩,w,
    fun x => E.exact_minimal F M roots (fromRing x),?_,?_,?_⟩
  · intro m n c
    exact E.cancellation_counts F M (fromRing (j ⟨m,n,c⟩)) c
  · intro z h₀
    have q := a.fixed_ambient b roots (v.1.mp z) h₀
    exact ⟨(E.split_contact M).trans (q.trans (F.split_contact M).symm),v.2.2.2.2 z h₀⟩
  · intro z _ _ d d'
    exact E.fixed_three F M d d' roots (f.mp z)

#print axioms original_conditions
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end

