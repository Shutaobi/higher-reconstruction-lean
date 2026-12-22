import HigherReconstruction.HTBound
import HigherReconstruction.GGZariski
import HigherReconstruction.FVGerm

/-!
# Intrinsic regular local locus, the exact line of singular primes, and the Čech comparison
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



open ResidueDual.Node.Sing Moment.Transfer

def Locus : Set (Ideal (BaseRing c)) :=
  {q | q.IsPrime ∧ ¬RegularAt (equation c) (upstairs c q)}

theorem regular_iff {q : Ideal (BaseRing c)} (hq : q.IsPrime) :
    RegularAt (equation c) (upstairs c q) ↔ ¬ RingHom.ker (readSection c) ≤ q := by
  rw [←above_ker]
  exact ⟨fun a b => singular_on c (hq.comap _) b a,
    regular_off c (hq.comap _) (upstairs_le c q)⟩

theorem smooth_iff_regular (q : Ideal (BaseRing c)) [hq : q.IsPrime] :
    Zariski.smooth c q ↔ RegularAt (equation c) (upstairs c q) :=
  (Zariski.smooth_iff c q).trans (regular_iff c hq).symm

theorem locus_eq : Locus c =
    {q : Ideal (BaseRing c) | q.IsPrime ∧ RingHom.ker (readSection c) ≤ q} := by
  ext q
  simp only [Locus,Set.mem_setOf]
  exact and_congr_right fun h => by rw [regular_iff c h,not_not]

theorem locus_dimension : FiniteQuotient.DimensionAtMostOne (Locus c) :=
  (locus_eq c).symm ▸ at_most_one c

attribute [local instance] local_ring

theorem generic_singular : RingHom.ker (readSection c) ∈ Locus c := by
  rw [locus_eq];exact ⟨RingHom.ker_isPrime _,le_rfl⟩

theorem strict_generic : RingHom.ker (readSection c) < maximalIdeal (BaseRing c) := by
  refine lt_of_le_not_ge (le_maximalIdeal (RingHom.ker_isPrime _).ne_top) (fun h => ?_)
  have hx : Ideal.Quotient.mk (equation c) 𝕋 ∈ maximalIdeal (BaseRing c) := by
    intro u
    have w := u.map (readSection c)
    change IsUnit (singSection c 𝕋) at w
    rw [singSection_X,sectionVars] at w
    have v := w.map PowerSeries.constantCoeff
    rw [PowerSeries.constantCoeff_X] at v
    exact not_isUnit_zero v
  have z : singSection c 𝕋 = 0 := h hx
  rw [singSection_X,sectionVars] at z
  exact PowerSeries.X_ne_zero z

theorem closed_singular : maximalIdeal (BaseRing c) ∈ Locus c := by
  rw [locus_eq];exact ⟨inferInstance,(strict_generic c).le⟩

theorem only_two (q : Ideal (BaseRing c)) :
    q ∈ Locus c ↔ q = RingHom.ker (readSection c) ∨ q = maximalIdeal (BaseRing c) := by
  constructor
  · intro a
    have h := a
    rw [locus_eq] at h
    have m := le_maximalIdeal h.1.ne_top
    by_contra! hn
    exact locus_dimension c _ q _ (RingHom.ker_isPrime _) h.1 inferInstance
      (generic_singular c) a (closed_singular c) (lt_of_le_of_ne h.2 (Ne.symm hn.1))
      (lt_of_le_of_ne m hn.2)
  · rintro (rfl|rfl)
    · exact generic_singular c
    · exact closed_singular c

#print axioms smooth_iff_regular
#print axioms locus_eq
#print axioms only_two

end HigherReconstruction.D5Contact.Formal.Geometry.Local

