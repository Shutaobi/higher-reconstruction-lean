import HigherReconstruction.DiagonalBRTVEntryFormula

/-! The same two literal labels have the very same homogeneous
matrix submodule at equal-parity degrees. Its scalar sign also
agrees. The cochain regrade keeps every original matrix entry
and supplies no cohomological or shift claim. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v

namespace Shape
variable {A : Type v} [CommRing A]

theorem entries_eq_of_same_parity21 (s t : Shape) {m n : ℤ} (e : m%2=n%2) :
    s.entries t A m = s.entries t A n := by
  apply Submodule.ext
  intro x
  rw [parity,parity]
  simp only [show ∀ z : ℤ, (m+z)%2=(n+z)%2 by intro z; omega]
end Shape

theorem literalTwist_eq_of_parity21 {M : Type v} [AddCommGroup M] {m n : ℤ}
    (e : m%2=n%2) (x : M) : twist m x = twist n x := by
  unfold twist
  rw [e]

variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable {Q T : Label f} {m n : ℤ}
private abbrev literalRegradeCochainTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalRegradeCochainTable21 φ f
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

def literalCochainParityRegrade21 (e : m%2=n%2) (x : ((L₀).hom Q T).X n) :
    ((L₀).hom Q T).X m := by
  have hx : raw φ x ∈ Q.down.size.entries T.down.size A m := by
    rw [Shape.entries_eq_of_same_parity21 (A:=A) Q.down.size T.down.size e]
    exact x.property
  exact ⟨raw φ x,hx⟩

theorem literalCochainParityRegrade_raw21 (e : m%2=n%2) (x : ((L₀).hom Q T).X n) :
    raw φ (literalCochainParityRegrade21 φ e x) = raw φ x := rfl

#print axioms Shape.entries_eq_of_same_parity21
#print axioms literalTwist_eq_of_parity21
#print axioms literalCochainParityRegrade_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
