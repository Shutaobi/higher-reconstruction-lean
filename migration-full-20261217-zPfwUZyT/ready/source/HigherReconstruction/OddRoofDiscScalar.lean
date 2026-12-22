import HigherReconstruction.OddRoofDiscContact
import HigherReconstruction.ContactPolyvectorPath
/-! Scalar projection of the actual Schouten gauge equation. Only
information used by residual_contact_of_gauge_path is retained. The
orientation is from v(0) to v(1), while the integrating automorphism
takes v(1) back to v(0). Finite zigzags require no single-edge choice. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

structure ScalarGauge (W : ℕ) (G F : MvPowerSeries I k) where
  ord : Option I → Option I → Prop
  dec : DecidableRel ord
  p : ℕ → Poly k I
  q : ℕ → Poly k I
  v : ℕ → MvPowerSeries I k
  b : ℕ → MvPowerSeries I k
  a : ℕ → I → MvPowerSeries I k
  d : ℕ → ℕ
  cut : ℕ → ℕ
  even : ∀ t i, p t {i} = 0
  p0 : ∀ t, p t ∅ = mon 1 (v t)
  qa : ∀ t j, q t {Option.some j} = mon 0 (a t j)
  qb : ∀ t, q t {none} = -(mon 0 (b t))
  gauge : letI := dec
          ∀ n, ((n+1 : ℕ) : k) • p (n+1) ∅ =
            ∑ s ∈ antidiagonal n, schoutenEvenOdd ord (p s.2) (q s.1) ∅
  aw : ∀ t j e, coeff e (a t j) ≠ 0 → 0 < ((W : ℤ)-1)*((e.degree : ℤ)-1)
  bw : ∀ t e, coeff e (b t) ≠ 0 → 0 < ((W : ℤ)-1)*(e.degree : ℤ)
  apoly : ∀ n t, d n < t → ∀ j, a t j ∈ coordIdeal k I ^ n
  bpoly : ∀ n t, d n < t → b t ∈ coordIdeal k I ^ n
  vpoly : ∀ n t, cut n < t → v t ∈ coordIdeal k I ^ n
  zero : v 0 = G
  one : ∀ n, valueAtOne (fun t => Adic.cut (k:=k) (coordIdeal k I) n (v t)) (cut n) =
    Adic.cut (k:=k) (coordIdeal k I) n F

def ScalarJoined (W : ℕ) : MvPowerSeries I k → MvPowerSeries I k → Prop :=
  Relation.EqvGen (fun G F => Nonempty (ScalarGauge W G F))

variable {F G : MvPowerSeries I k} {W : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem neg_contact : Polar.Contact (-G) (-F) ↔ Polar.Contact G F := by
  constructor
  · rintro ⟨φ,u,hu,e⟩
    rw [map_neg,mul_neg,neg_inj] at e
    exact ⟨φ,u,hu,e⟩
  · rintro ⟨φ,u,hu,e⟩
    exact ⟨φ,u,hu,by rw [map_neg,mul_neg,e]⟩

variable [CharZero k]

theorem edge_contact (hW : 1 < W) (z : ScalarGauge W G F) : Polar.Contact G F := by
  letI := z.dec
  obtain ⟨φ,u,_,_,e⟩ := residual_contact_of_gauge_path z.ord z.p z.q z.v z.b z.a W hW
    F G z.d z.cut z.even z.p0 z.qa z.qb z.gauge z.aw z.bw z.apoly z.bpoly z.vpoly z.zero z.one
  apply Polar.Contact.symm
  refine ⟨φ,↑u⁻¹,(u⁻¹).isUnit,?_⟩
  rw [← e,mul_comm (↑u⁻¹ : MvPowerSeries I k),mul_assoc,Units.mul_inv,mul_one]

theorem component_contact (hW : 1 < W) (z : ScalarJoined W G F) : Polar.Contact G F := by
  induction z with
  | rel a b e => exact edge_contact hW e.some
  | refl a => exact Polar.Contact.refl a
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ f g => exact f.trans g

#print axioms neg_contact
#print axioms edge_contact
#print axioms component_contact
end HigherReconstruction.OddRoof.DiscChart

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

open DiscChart
variable {W : ℕ} {f : MvPowerSeries I k} {h : MvPowerSeries J k}

theorem path_contact (hW : 1 < W) (z : ScalarJoined W f (normalized L h)) :
    Polar.Contact f h :=
  (normalized_contact_iff L).mp (component_contact hW z)

/-- Manuscript convention: initial and terminal corrections have scalar
parts −u f and −u normalized(h), with dγ/dt = [γ,ξ]. -/
theorem signed_path_contact (hW : 1 < W) (z : ScalarJoined W (-f) (-(normalized L h))) :
    Polar.Contact f h :=
  (normalized_contact_iff L).mp (neg_contact.mp (component_contact hW z))

#print axioms path_contact
#print axioms signed_path_contact
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
