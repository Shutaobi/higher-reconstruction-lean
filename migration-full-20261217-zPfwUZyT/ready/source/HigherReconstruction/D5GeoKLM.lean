import HigherReconstruction.D5GeoMirror
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd

/-!
# Passing a holomorphic lift to its derivative

External input: Kriegl–Losik–Michor, Theorem 5.4, specialized to the
complex Weyl orbit space of D₅, with the ordinary first derivative of
a biholomorphism recorded by its directional limits. A biholomorphism
preserving the principal stratum and the reflection divisor lifts
holomorphically. The parameter `hol` below is the predicate of being a
biholomorphism in the chosen complex quotient coordinates.

The graded condition, equivariance of the derivative on the quotient
and its normalizer property are NOT part of this input. They are proved
below as in Schwarz, Proposition 4.1(2),(3). At this stage no
biholomorphic lifting theorem is claimed over an arbitrary field.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]

open Filter Topology

namespace QuotientMap
variable {B : Type*} (Q : QuotientMap K B)

def disc (b : B) : Prop := ∃ v, Q.proj v = b ∧ Mirror v
def regular (b : B) : Prop := ∀ v, Q.proj v = b → Principal v

theorem regular_iff (b : B) : Q.regular b ↔ ¬ Q.disc b := by
  unfold regular disc
  simp only [principal_iff,not_exists,not_and]

/-- All D₅ reflection hyperplanes have multiplicity two in the KLM divisor. -/
def order (b : B) : ℕ := by classical exact if Q.disc b then 2 else 0

def Graded (ρ : B ≃ B) : Prop := ∀ s b, ρ (Q.dilation s b) = Q.dilation s (ρ b)

theorem graded_zero {ρ : B ≃ B} (h : Q.Graded ρ) : ρ (Q.proj 0) = Q.proj 0 := by
  obtain ⟨v,e⟩ := Q.onto (ρ (Q.proj 0))
  have a := h 0 (Q.proj 0)
  rw [← Q.homogeneous,← e,← Q.homogeneous,zero_smul,zero_smul] at a
  exact a

variable [TopologicalSpace K]

/-- The directional derivative at the origin of the lift is invertible.
It is not asserted a priori to cover the original base map. -/
def FirstOrderLift (ρ : B ≃ B) : Prop :=
  ∃ (F : Vec K ≃ Vec K) (L : GL K), (∀ v, Q.proj (F v) = ρ (Q.proj v)) ∧
    ∀ v, Tendsto (fun s : K => s⁻¹ • (F (s • v) - F 0)) (𝓝[≠] 0) (𝓝 (L v))

def KLM (hol : (B ≃ B) → Prop) : Prop :=
  ∀ ρ, hol ρ → (∀ b, Q.regular (ρ b) ↔ Q.regular b) →
    (∀ b, Q.order (ρ b) = Q.order b) → Q.FirstOrderLift ρ

theorem lifted {hol : (B ≃ B) → Prop} (klm : Q.KLM hol) {ρ : B ≃ B}
    (hh : hol ρ) (h : ∀ b, Q.disc (ρ b) ↔ Q.disc b) : Q.FirstOrderLift ρ := by
  refine klm ρ hh (fun b => ?_) (fun b => ?_)
  · rw [regular_iff,regular_iff,h]
  · by_cases hb : Q.disc b
    · rw [order,order,if_pos hb,if_pos ((h b).mpr hb)]
    · rw [order,order,if_neg hb,if_neg (mt (h b).mp hb)]

variable [TopologicalSpace B] [T2Space B] [(𝓝[≠] (0:K)).NeBot]

theorem derivative (hc : Continuous Q.proj) {ρ : B ≃ B} (hg : Q.Graded ρ)
    (hl : Q.FirstOrderLift ρ) :
    ∃ L : GL K, (∀ v, Q.proj (L v) = ρ (Q.proj v)) ∧ Normalizes L := by
  obtain ⟨F,L,hf,hd⟩ := hl
  have hz : F 0 = 0 := Q.zero_fibre ((hf 0).trans (Q.graded_zero hg))
  have h (v) : Q.proj (L v) = ρ (Q.proj v) := by
    have dv := hd v
    simp only [hz,sub_zero] at dv
    have a := (hc.tendsto (L v)).comp dv
    apply tendsto_nhds_unique a
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    change ρ (Q.proj v) = Q.proj (s⁻¹ • F (s • v))
    apply Q.scales hs'
    rw [← Q.homogeneous,smul_inv_smul₀ hs',hf,Q.homogeneous,hg]
  exact ⟨L,h,Q.lift_normalizes ρ L h⟩

end QuotientMap

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
