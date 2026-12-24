import HigherReconstruction.PaperJoins.Sec033ActualAdicRightEndpointOfZeroEuler
import HigherReconstruction.PaperJoins.Sec033ActualEtaFreePolyvectorSourceProjection
import HigherReconstruction.OddRoofPolySource

/-! Actual scalar flow of a relative polyvector interval: the very
Euler read B(q) in the manuscript is zero, so the genuine adic
endpoint is right equivalence. This is conditional on the existence of
a relative interval, not a deduction from an absolute interval. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.OddRoof.DiscChart
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1300000

omit [CharZero k] in
/-- Exact absence of the original Euler coefficient, by evaluating the
original monomial read at its actual zero Laurent exponent. -/
theorem actualRelativeStepEulerZero33 {o : Labels I} {W : ℕ} {G F : Poly k I}
    (r : Step o W G F) (hw : 1<W) (h : ∀ t, EtaFree33 (r.q t)) :
    ∀ t, (r.scalar hw).b t=0 := by
  intro t
  let z := r.scalar hw
  have h0 : z.q t {none}=0 := h t {none} (by simp)
  have e : -(mon 0 (z.b t))=0 := (z.qb t).symm.trans h0
  have e' : mon 0 (z.b t)=0 := neg_eq_zero.mp e
  have ev := congrArg (fun z : La k I => z (0:ℤ)) e'
  change Finsupp.single (0:ℤ) (z.b t) 0=0 at ev
  rw [Finsupp.single_eq_same] at ev
  exact ev

/-- The original scalar gauge produces the original adic derivation
and the same coefficient sequence. At every finite jet no multiplier
survives because its actual Euler coefficient is zero. -/
theorem actualScalarGaugeRightOfZeroEuler33 {W : ℕ} {G F : MvPowerSeries I k}
    (z : ScalarGauge W G F) (hw : 1<W) (hb : ∀ t,z.b t=0) :
    ∃ g : MvPowerSeries I k ≃ₐ[k] MvPowerSeries I k,
      g F=G := by
  letI := z.dec
  letI : IsAdicComplete (coordIdeal k I) (MvPowerSeries I k) := coordinate_adic_complete
  let P : Adic.Path (k:=k) (coordIdeal k I) F G := {
    D q := vector (z.a q)
    b := z.b
    v := z.v
    d := z.d
    M := z.cut
    derivation q := vector_leibniz (z.a q)
    raise q := vector_raises (coordIdeal k I) (z.a q) (fun i => weighted_vector_order W hw (z.a q i) (z.aw q i))
    bsmall q := by rw [hb q]; exact (coordIdeal k I).zero_mem
    Dpoly := vector_time_bound (coordIdeal k I) z.a z.d z.apoly
    bpoly := z.bpoly
    vpoly := z.vpoly
    ode := scalar_gauge_ode z.ord z.p z.q z.v z.b z.a z.even z.p0 z.qa z.qb z.gauge
    zero := z.zero
    one := z.one }
  obtain ⟨g,_,hg⟩ := Adic.Path.complete_right_of_zero_euler33 P hb
  exact ⟨g,hg⟩

/-- Relative intervals are the actual old Step objects whose two entire
coefficient series remain in the eta-free source. -/
def RelativeConnected33 (o : Labels I) (W : ℕ) (G F : Poly k I) : Prop :=
  Relation.EqvGen (fun x y => ∃ r : Step o W x y,
    (∀ t, EtaFree33 (r.p t)) ∧ (∀ t, EtaFree33 (r.q t))) G F

theorem actualRelativeConnectedRight33 {o : Labels I} {W : ℕ} {G F : Poly k I}
    (hw : 1<W) (h : RelativeConnected33 o W G F) :
    ∃ g : MvPowerSeries I k ≃ₐ[k] MvPowerSeries I k,
      g (H F)=H G := by
  induction h with
  | rel a b e =>
    obtain ⟨r,_,hr⟩ := e
    exact actualScalarGaugeRightOfZeroEuler33 (r.scalar hw) hw (actualRelativeStepEulerZero33 r hw hr)
  | refl a => exact ⟨AlgEquiv.refl,rfl⟩
  | symm a b _ ih =>
    obtain ⟨g,hg⟩:=ih
    exact ⟨g.symm,by rw [← hg,g.symm_apply_apply]⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨g',hg'⟩ := ih'
    exact ⟨g'.trans g,by change g (g' (H c))=H a; rw [hg',hg]⟩

theorem actualRelativeSourceRight33 {o : Labels I} {W : ℕ} {f g : MvPowerSeries I k}
    (hw : 1<W) (h : RelativeConnected33 o W (source f) (source g)) :
    ∃ e : MvPowerSeries I k ≃ₐ[k] MvPowerSeries I k, e g=f := by
  obtain ⟨e,he⟩ := actualRelativeConnectedRight33 hw h
  rw [source_H,source_H,map_neg,neg_inj] at he
  exact ⟨e,he⟩

#print axioms actualRelativeStepEulerZero33
#print axioms actualScalarGaugeRightOfZeroEuler33
#print axioms actualRelativeConnectedRight33
#print axioms actualRelativeSourceRight33
end HigherReconstruction.OddRoof.DiscChart.Weight
