import HigherReconstruction.HRSquare
import HigherReconstruction.PeifferNodeLocus

/-!
# The reduced section in the quotient, with its intrinsic dimension bound
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



def readAxis : BaseRing c →ₐ[K] Singular.O K where
  toRingHom := readSection c
  commutes' a := (singSection c).commutes a

theorem read_axis_mk (f : S K) :
    readAxis c (Ideal.Quotient.mk _ f) = singSection c f := rfl

theorem read_onto : Function.Surjective (readAxis c) :=
  fun a => ⟨Ideal.Quotient.mk _ (Section.axis a),on_axis c a⟩

abbrev upstairs (q : Ideal (BaseRing c)) := q.comap (Ideal.Quotient.mk (equation c))

omit [CharZero K] in
theorem upstairs_le (q : Ideal (BaseRing c)) : equation c ≤ upstairs c q := by
  intro r hr
  change Ideal.Quotient.mk _ r ∈ q
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  exact q.zero_mem

theorem above_ker (q : Ideal (BaseRing c)) :
    RingHom.ker (singSection c) ≤ upstairs c q ↔ RingHom.ker (readSection c) ≤ q := by
  constructor
  · intro h z hz
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact h hz
  · intro h f hf
    exact h hf

theorem above_square {q : Ideal (BaseRing c)} (hq : q.IsPrime) :
    At (upstairs c q) ((upstairs c q)^2) (H_c c) ↔ RingHom.ker (readSection c) ≤ q :=
  (parameter_failure c (hq.comap _) (upstairs_le c q)).trans (above_ker c q)

theorem at_most_one :
    FiniteQuotient.DimensionAtMostOne {p : Ideal (BaseRing c) |
      p.IsPrime ∧ RingHom.ker (readSection c) ≤ p} := by
  intro P Q N _ q z h _ _
  exact ResidueDual.Node.one_dimensional (readAxis c) (read_onto c) q z h.2

#print axioms readAxis
#print axioms above_square
#print axioms at_most_one

end HigherReconstruction.D5Contact.Formal.Geometry.Local

