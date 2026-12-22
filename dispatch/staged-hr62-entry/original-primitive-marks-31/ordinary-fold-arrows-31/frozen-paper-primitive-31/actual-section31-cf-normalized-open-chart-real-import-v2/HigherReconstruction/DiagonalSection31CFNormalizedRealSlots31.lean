import HigherReconstruction.DiagonalSection31CFPrintedNormalizedAngle31
import Mathlib.Data.Real.Basic

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

/-- Before dividing by the common positive real affine action, the very
same ordered upper-half-plane and real ground configuration. This record
is used only to compare coordinates, not as a new graph integration domain. -/
structure CF31RawRealConfiguration (b n : ℕ) where
  aerials : Fin (b+1) → ℝ × ℝ
  grounds : Fin n → ℝ
  positive : ∀ i, 0 < (aerials i).2
  distinct : Function.Injective aerials
  ordered : StrictMono grounds

namespace CF31RawRealConfiguration
variable {b n : ℕ} (p : CF31RawRealConfiguration b n)

def normalizedSlots : Chart ℝ b n := fun j =>
  match j with
  | .inl (i, false) => (cf31NormalizePoint (p.aerials 0) (p.aerials i.succ)).1
  | .inl (i, true) => (cf31NormalizePoint (p.aerials 0) (p.aerials i.succ)).2
  | .inr i => (cf31NormalizePoint (p.aerials 0) (p.grounds i, 0)).1

theorem normalizedSlots_aerial (i : Fin (b+1)) :
    aerial p.normalizedSlots i = cf31NormalizePoint (p.aerials 0) (p.aerials i) := by
  cases i using Fin.cases with
  | zero =>
    change ((0 : ℝ), (1 : ℝ)) = cf31NormalizePoint (p.aerials 0) (p.aerials 0)
    exact (cf31NormalizePoint_anchor (p.positive 0).ne').symm
  | succ i =>
    change ((cf31NormalizePoint (p.aerials 0) (p.aerials i.succ)).1,
      (cf31NormalizePoint (p.aerials 0) (p.aerials i.succ)).2) = _
    rfl

theorem normalizedSlots_ground (i : Fin n) :
    point p.normalizedSlots (.inr i) = cf31NormalizePoint (p.aerials 0) (p.grounds i, 0) := by
  apply Prod.ext
  · rfl
  · exact (cf31NormalizePoint_ground (p.aerials 0) (p.grounds i)).symm

theorem normalizedSlots_point (i : Vertex b n) :
    point p.normalizedSlots i =
      cf31NormalizePoint (p.aerials 0) (Sum.elim p.aerials (fun j => (p.grounds j, 0)) i) := by
  cases i with
  | inl i => exact p.normalizedSlots_aerial i
  | inr j => exact p.normalizedSlots_ground j

end CF31RawRealConfiguration

#print axioms CF31RawRealConfiguration.normalizedSlots_aerial
#print axioms CF31RawRealConfiguration.normalizedSlots_ground
#print axioms CF31RawRealConfiguration.normalizedSlots_point
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
