import HigherReconstruction.D5GeoHyperplane
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Boubakri–Greuel–Markwig, Theorem 2.1(a), and its §8 application

The only outside theorem parameter here is the general three-variable
right-determinacy criterion (arXiv:1005.4503v3, p.4), with its
algebraically closed field hypothesis and the exact numerical bound.
The order, gradient ideal, ideal inclusion and seventh-order estimate
are all proved for the family, not supplied as interfaces.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Surface
open Singular Chart
open MvPowerSeries (X C monomial)
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)

local notation "𝔞" => vars K
local notation "𝕁" => jac (surf : Ring3 K)
local notation "𝕋" => (X V.t : S K)
local notation "𝕐" => (X V.y : S K)
local notation "ℤz" => (X V.z : S K)
local notation "𝕏" => (X V.x : S K)


def Closed (F : Type*) [Field F] : Prop :=
  ∀ p : Polynomial F, 0 < p.natDegree → ∃ r : F, p.eval r = 0

def RightDetermined (f : Ring3 K) (n : ℕ) : Prop :=
  ∀ g : Ring3 K, g - f ∈ 𝔞^(n+1) → ∃ e : Ring3 K ≃ₐ[K] Ring3 K, e f = g

/-- External theorem, specialized only to three variables. The formula
d + o = 2*k + 2 uses ordinary natural arithmetic without truncated subtraction. -/
def BGM (F : Type*) [Field F] : Prop :=
  Closed F → ∀ (f : Ring3 F) (k o d : ℕ), f ≠ 0 → f ∈ (vars F)^2 →
    f.order = o → (vars F)^(k+2) ≤ (vars F)^2 * jac f →
    d+o = 2*k+2 → RightDetermined f d

omit [CharZero K] in
theorem surface_nonzero : (surf : Ring3 K) ≠ 0 := by
  intro h
  have e := order_two (K:=K)
  rw [h,MvPowerSeries.order_zero] at e
  norm_num at e

theorem six_determined (bgm : BGM K) (closed : Closed K) :
    RightDetermined (surf : Ring3 K) 6 :=
  bgm closed _ 3 2 6 surface_nonzero square_mem
    (by simpa using (order_two (K:=K))) criterion rfl

theorem hyperplane_type (bgm : BGM K) (closed : Closed K) (c a b d : K) :
    ∃ e : Ring3 K ≃ₐ[K] Ring3 K, e surf = cut a b d (H_c c) :=
  six_determined bgm closed _ (order_seven a b d c)

abbrev SurfaceQuot (f : Ring3 K) := Ring3 K ⧸ Ideal.span ({f} : Set (Ring3 K))

theorem cut_equiv (bgm : BGM K) (closed : Closed K) (c a b d : K) :
    Nonempty (SurfaceQuot (cut a b d (H_c c)) ≃ₐ[K] SurfaceQuot (surf : Ring3 K)) := by
  obtain ⟨e,he⟩ := hyperplane_type bgm closed c a b d
  refine ⟨(Ideal.quotientEquivAlg _ _ e ?_).symm⟩
  rw [Ideal.map_span,Set.image_singleton]
  exact congrArg (fun g : Ring3 K => Ideal.span ({g} : Set (Ring3 K))) he.symm

end Surface

end HigherReconstruction.D5Contact.Formal.Geometry
