import HigherReconstruction.FNUpper
import HigherReconstruction.D5GeoNormality

/-!
# The actual D₅ section has codimension two without a height-theorem input
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)



omit [CharZero K] in
theorem proper_section : RingHom.ker (singSection c) < maximalIdeal (S K) := by
  refine lt_of_le_not_ge (le_maximalIdeal (RingHom.ker_isPrime _).ne_top) (fun h => ?_)
  have hx : MvPowerSeries.X t ∈ maximalIdeal (S K) := by
    change ¬IsUnit (MvPowerSeries.X t : S K)
    rw [MvPowerSeries.isUnit_iff_constantCoeff,MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have he := h hx
  rw [RingHom.mem_ker,singSection_X,sectionVars] at he
  exact PowerSeries.X_ne_zero he

theorem exact_codimension :
    Two (equation c) (RingHom.ker (singSection c)) ∧
    ¬Three (equation c) (RingHom.ker (singSection c)) := by
  letI := ambient_noetherian K
  letI : IsDomain (S K) := NoZeroDivisors.to_isDomain _
  letI := RingHom.ker_isPrime (singSection c)
  exact ⟨lower c (RingHom.ker_isPrime _) le_rfl,
    Prime.upper (disk_system K) _ (proper_section c) (H_nonzero c)⟩

theorem normal_of_serre (s : Serre (S K)) :
    Normal (S K ⧸ equation c) :=
  normal c (ambient_noetherian K) (regularParameter K) (hypersurfaceCM K) s

#print axioms exact_codimension
#print axioms normal_of_serre
end HigherReconstruction.D5Contact.Formal.Geometry.Local

