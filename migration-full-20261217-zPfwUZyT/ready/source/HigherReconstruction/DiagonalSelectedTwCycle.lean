import HigherReconstruction.DiagonalSelectedTwActual
import HigherReconstruction.DiagonalKnorrerEndpoint
import HigherReconstruction.PeifferKnorrerRank

/-! Full cycle in Theorem 2.1. In the descent direction the primitive
quasi-isomorphism is not available over the original field. In particular
the reverse implication from the contact profile must not assume one.
Count the residual variables directly on the cotangent spaces of the
two formal disks, even for the zero power series. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open FormalSeriesPartial PointRecovery.Morita HHPrimitive
open BRTV BRTV.Hyperbolic
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000

namespace Tangent
variable {k I J : Type} [Field k] [Fintype I] [Fintype J]

def form : (I → k) →ₗ[k] P k I where
  toFun x := ∑ i, x i • X i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i, (a * x i) • (X i : P k I)) = a • ∑ i, x i • (X i : P k I)
    simp only [smul_smul,Finset.smul_sum]

theorem columns (x : I → k) : Splits (form x) (fun i => C (x i)) := by
  change (∑ i, X i * C (x i)) = ∑ i, x i • (X i : P k I)
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,MvPowerSeries.algebraMap_apply,mul_comm]; rfl

theorem linear_part (x : I → k) (i : I) : coeff (bump i) (form x) = x i := by
  rw [first_coeff (columns x),constantCoeff_C]

omit [Fintype I] [Fintype J] in
theorem maximal (e : P k I ≃ₐ[k] P k J) {f : P k I} (h : constantCoeff f = 0) :
    e f ∈ IsLocalRing.maximalIdeal (P k J) := by
  change ¬ IsUnit (e f)
  intro g
  have ne : IsUnit f := by simpa using g.map e.symm
  exact (show ¬ IsUnit f from (Fibre.max_iff _).mpr h) ne

variable (e : P k I ≃ₐ[k] P k J)
def first : (I → k) →ₗ[k] (J → k) :=
  LinearMap.pi fun j => (coeff (bump j)).comp (e.toLinearMap.comp form)

theorem detect (x : I → k) (h : first e x = 0) : x = 0 := by
  have zero := maximal e (constant_zero (columns x))
  obtain ⟨b,hb⟩ := exists_splitting (e (form x)) ((Fibre.max_iff _).mp zero)
  have b0 (j : J) : constantCoeff (b j) = 0 :=
    (first_coeff hb j).symm.trans (congrFun h j)
  have two : form x ∈ IsLocalRing.maximalIdeal (P k I)^2 := by
    rw [← e.symm_apply_apply (form x),← hb,map_sum,sq]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_mul (maximal e.symm (constantCoeff_X j)) (maximal e.symm (b0 j))
  exact funext fun i => (linear_part x i).symm.trans (vanishes_linear two i)

include e in
theorem rank : Fintype.card I ≤ Fintype.card J := by
  have inj : Function.Injective (first e) := by
    intro x y h
    exact sub_eq_zero.mp (detect e (x-y) (by rw [map_sub,h,sub_self]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem size {f : P k I} {g : P k J} (c : Contact f g) :
    Fintype.card I = Fintype.card J := by
  obtain ⟨u,_⟩ := c
  exact le_antisymm (rank u) (rank u.symm)

#print axioms linear_part
#print axioms detect
#print axioms size
end Tangent


variable {k I I' J J' : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Fintype J']
    (D : Split k I J) (E : Split k I' J')

/-- Rank in precisely the displayed coordinates: every hyperbolic pair
contributes two, the remaining square contributes one if present. -/
def quadraticCount : ℕ := 2 * Fintype.card J + if D.o.isSome then 1 else 0

/-- (ii): there is no separate residual dimension hypothesis. -/
def SameProfile : Prop :=
  Contact D.h E.h ∧ D.quadraticCount % 2 = E.quadraticCount % 2

theorem parity_iff :
    D.quadraticCount % 2 = E.quadraticCount % 2 ↔ D.o.isSome = E.o.isSome := by
  unfold quadraticCount
  cases D.o.isSome <;> cases E.o.isSome <;> simp

theorem profile_dimensions (p : D.SameProfile E) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      (0 < Fintype.card J' - Fintype.card J ↔ Fintype.card I < Fintype.card I') ∧
      (0 < Fintype.card J - Fintype.card J' ↔ Fintype.card I' < Fintype.card I) ∧
      Fintype.card I + 2 * (Fintype.card J' - Fintype.card J) =
        Fintype.card I' + 2 * (Fintype.card J - Fintype.card J') := by
  have h := Tangent.size p.1
  have a := D.ambient_card
  have b := E.ambient_card
  rw [h,(D.parity_iff E).mp p.2] at a
  have step (i j m n t : ℕ) (x : i = 2*m+t) (y : j = 2*n+t) :
      (0 < n - m ↔ i < j) ∧ (0 < m - n ↔ j < i) ∧
      i + 2*(n-m) = j + 2*(m-n) := by omega
  exact ⟨h,step _ _ _ _ _ (by simpa only [Nat.add_assoc] using a)
    (by simpa only [Nat.add_assoc] using b)⟩

/-- (iii): genuine complete local quotients, not a numerical stabilizing
criterion. The numbers of extra pairs are quantified, but pairs may
only be added on the smaller side and must equalize the dimensions. -/
def SmallerIsomorphic : Prop :=
  ∃ m n : ℕ, (0 < m ↔ Fintype.card I < Fintype.card I') ∧
    (0 < n ↔ Fintype.card I' < Fintype.card I) ∧
    Fintype.card I + 2*m = Fintype.card I' + 2*n ∧
    Nonempty (rings D.potential m ≃ₐ[k] rings E.potential n)

variable [CharZero k]

theorem stabilize (roots : Block.RootCondition k) (p : D.SameProfile E) :
    D.SmallerIsomorphic E := by
  let m := Fintype.card J' - Fintype.card J
  let n := Fintype.card J - Fintype.card J'
  have count : Fintype.card (Pairs J m) = Fintype.card (Pairs J' n) := by
    rw [pairs_card,pairs_card]
    dsimp [m,n]
    omega
  obtain ⟨_,smaller,bigger,eq⟩ := D.profile_dimensions E p
  refine ⟨m,n,smaller,bigger,eq,?_⟩
  have par := (D.parity_iff E).mp p.2
  have odd := (D.iterate_o m).trans (par.trans (E.iterate_o n).symm)
  have con := (D.iterate_h m).symm.trans (p.1.trans (E.iterate_h n))
  have f := (D.iterate m).extend_contact (E.iterate n) roots odd con count
  rw [D.iterate_potential,E.iterate_potential] at f
  exact f.quotient

theorem fixed_ambient (roots : Block.RootCondition k) (p : D.SameProfile E)
    (d : Fintype.card I = Fintype.card I') : Contact D.potential E.potential := by
  obtain ⟨_,h,g,_⟩ := D.profile_dimensions E p
  exact D.extend_contact E roots ((D.parity_iff E).mp p.2) p.1 (by omega)

#print axioms parity_iff
#print axioms profile_dimensions
#print axioms stabilize
#print axioms fixed_ambient

open HigherReconstruction.Periodic (Cat)

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
    [IsLocalRing R] [IsLocalRing R'] {Z : Singularity k R} {Z' : Singularity k R'}

/-- Named geometric support comparison for one enhancement. The finite
endomorphism test on the chosen supported dg category is not a field. -/
structure SupportModel (Z : Singularity k R) where
  O : Type 1
  L : Cat.{0} O
  [enriched : Cat.Enriched k L]
  z : Cat.DG k L
  x : O
  rep : Cat.Rep k R O
  at_point : Presentation Z z x
  sign : z.ConeConvention
  local_test : rep.Geometry L x

omit [CharZero k] in
theorem on_point (e : R ≃ₐ[k] Hyp D.potential) (m : SupportModel Z) : AtClosedPoint Z := by
  letI : Cat.Enriched k m.L := m.enriched
  let s := Fibre.ofEquiv e
  letI : IsNoetherianRing R := s.noetherian
  exact finite_at_point s (full_order D) m.at_point m.sign m.local_test

variable (e : R ≃ₐ[k] Hyp D.potential) (f : R' ≃ₐ[k] Hyp E.potential)
    (src : BRTVon Z) (src' : BRTVon Z')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)

include e f src src' nz nz' in
omit [CharZero k] in
/-- (iii) to (iv). The *same* singularity at the left stabilized
quotient is evaluated at its given presentation and at the one carried
by the ring isomorphism. Only H⁰ Knörrer periodicity is supplied. -/
theorem full_on (charts : GeometricAt k) (kn : Periodicity k)
    {m n : ℕ} (w : rings D.potential m ≃ₐ[k] rings E.potential n) :
    Nonempty (OnPerfect Z'.model Z.model) := by
  have zm := iterate_nz nz m
  have zn := iterate_nz nz' n
  have dm := iterate_sq (full_order D) m
  have dn := iterate_sq (full_order E) n
  letI : IsLocalRing (rings D.potential m) := quotient_local _ dm
  obtain ⟨S,bs⟩ := charts _ zm dm
  have middle : Hyperbolic.Common w :=
    ⟨S,(bs _ zm dm AlgEquiv.refl).some.orlov,(bs _ zn dn w).some.orlov⟩
  let U := (src _ nz (full_order D) e).some
  let V := (src' _ nz' (full_order E) f).some
  let r := compare_full kn nz nz' (full_order D) (full_order E) middle U.orlov V.orlov
  let P₀ := intrinsicPerf Z.model (singular_ready nz (full_order D) U.orlov)
  let P₁ := intrinsicPerf Z'.model (singular_ready nz' (full_order E) V.orlov)
  exact ⟨P₁,P₀,r.symm⟩

include e f src src' nz nz' in
omit [CharZero k] in
theorem full_from_stable (charts : GeometricAt k) (kn : Periodicity k)
    (p : D.SmallerIsomorphic E) : Nonempty (OnPerfect Z'.model Z.model) := by
  obtain ⟨_,_,_,_,_,⟨w⟩⟩ := p
  exact D.full_on E e f src src' nz nz' charts kn w

include e f src src' nz nz' in
omit [CharZero k] in
/-- (iv) to (i). This argument works for an arbitrary equivalence
of the two full perfect presentations, not just the equivalence built
from a ring isomorphism. It never requires the two residue marks to
correspond. -/
theorem support_from_full (s : SupportModel Z) (t : SupportModel Z')
    (p : OnPerfect Z'.model Z.model) :
    Nonempty (OnPerfect Z'.supported Z.supported) := by
  let U := (src _ nz (full_order D) e).some
  let V := (src' _ nz' (full_order E) f).some
  let r := p.descend (singular_ready nz' (full_order E) V.orlov)
    (singular_ready nz (full_order D) U.orlov)
  obtain ⟨q⟩ := on_hulls (E.on_point f t) (D.on_point e s) r
  exact ⟨intrinsicPerf _ (supported_ready nz' (full_order E) V.orlov),
    intrinsicPerf _ (supported_ready nz (full_order D) U.orlov),q⟩

#print axioms on_point
#print axioms full_on
#print axioms full_from_stable
#print axioms support_from_full
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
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
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  (D : Split k I J) (E : Split k I' J')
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

/-- Theorem 2.1 on two actual split presentations.  The equivalences are
unmarked and at the level of perfect dg enhancements.  All additional
comparisons are stated on individual objects, rings or general input
theorems, not as an implication between these four propositions. -/
theorem four_conditions
    (e : R ≃ₐ[k] Hyp D.potential) (e' : R' ≃ₐ[k] Hyp E.potential)
    (src : BRTVon Z) (src' : BRTVon Z')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (al : Crossing.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.normalized.ordered h) (fixedLabels D.residual) (width D.residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    let c₁ := Nonempty (OnPerfect Z'.supported Z.supported)
    let c₂ := D.SameProfile E
    let c₃ := D.SmallerIsomorphic E
    let c₄ := Nonempty (OnPerfect Z'.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₁ → Fintype.card I = Fintype.card I' → Nonempty (R ≃ₐ[k] R')) := by
  let b₁ := Nonempty (OnPerfect Z'.supported Z.supported)
  let b₂ := D.SameProfile E
  let b₃ := D.SmallerIsomorphic E
  let b₄ := Nonempty (OnPerfect Z'.model Z.model)
  have f : b₁ → b₂ := by
    rintro ⟨p⟩
    obtain ⟨_,par,c⟩ := D.regular_to_contact E e e' src src' nz nz' p lh up mixed
      emb charts unit adj perf modules sq G μ scalar cf ex al cmp cos dr dr' ch nul
    exact ⟨c,(D.parity_iff E).mpr par⟩
  have g : b₂ → b₃ := D.stabilize E roots
  have v : b₃ → b₄ := D.full_from_stable E e e' src src' nz nz' geoBase kn
  have w : b₄ → b₁ := by
    rintro ⟨p⟩
    exact D.support_from_full E e e' src src' nz nz' s t p
  refine ⟨⟨f,fun y => w (v (g y))⟩,⟨g,fun y => f (w (v y))⟩,
    ⟨v,fun y => g (f (w y))⟩,⟨w,fun y => v (g (f y))⟩,?_⟩
  intro a eq
  obtain ⟨q⟩ := (D.fixed_ambient E roots (f a) eq).quotient
  exact ⟨(e.trans q).trans e'.symm⟩

#print axioms four_conditions
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end

