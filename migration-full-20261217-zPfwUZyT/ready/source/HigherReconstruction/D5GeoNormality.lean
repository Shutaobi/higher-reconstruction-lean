import HigherReconstruction.D5GeoCodimension
import HigherReconstruction.D5GeoSerre

/-!
# §8.3394–3396: codimension two and normality

The regular sequence and derivative argument yield the lower
prime-chain bound unconditionally. The upper bound uses just Krull.
For normality we need only the lower bound: the height theorem does
not enter the normality proof.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Local
open Singular V Section
open MvPowerSeries (X C HasSubst substAlgHom)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

open Height

omit [CharZero K] in
theorem differentiate_square (p : Ideal (S K)) {f : S K} (hf : f ∈ p^2) (j : V) :
    deriv j f ∈ p := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro u hu v hv
    rw [deriv_mul]
    exact p.add_mem (p.mul_mem_left _ hv) (p.mul_mem_right _ hu)
  · intro u v hu hv
    rw [deriv_add]
    exact p.add_mem hu hv

omit [CharZero K] in
theorem derivative_at {p : Ideal (S K)} (hp : p.IsPrime) {f : S K}
    (hf : f ∈ p) (h : At p (p^2) f) (j : V) : deriv j f ∈ p := by
  obtain ⟨s,hs,he⟩ := h
  have hg := differentiate_square p he j
  rw [deriv_mul] at hg
  have h' := p.sub_mem hg (p.mul_mem_left (deriv j s) hf)
  rw [add_sub_cancel_left] at h'
  exact (hp.mem_or_mem h').resolve_left hs

variable (c : K)

theorem equation_proper : equation c ≠ ⊤ := by
  intro h
  have e : equation c ≤ RingHom.ker (singSection c) := by
    rw [equation,Ideal.span_singleton_le_iff_mem]
    exact section_H_zero c
  exact (RingHom.ker_isPrime _).one_notMem (e (by rw [h];trivial))

theorem H_nonunit : ¬ IsUnit (H_c c : S K) := by
  intro u
  have v := u.map (singSection c)
  rw [section_H_zero] at v
  exact v.ne_zero rfl

theorem low_parameter {p : Ideal (S K)} (hp : p.IsPrime) (h : equation c ≤ p)
    (low : ¬Two (equation c) p) : ¬At p (p^2) (H_c c) := by
  intro he
  have hf : H_c c ∈ p := h (Ideal.subset_span (by simp))
  have d := derivative_at hp hf he
  apply low
  apply at_singular c hp
  rw [relative,Ideal.span_le]
  intro g hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact hf
  all_goals exact d _

theorem r_one (regular : RegularParameter K) : R1 (equation c) := by
  intro p hp h low
  exact regular p _ hp (h (Ideal.subset_span (by simp))) (low_parameter c hp h low) low

theorem s_two (cm : HypersurfaceCM K) : S2 (equation c) :=
  cm _ (H_nonzero c) (H_nonunit c)

theorem codimension_two (noeth : IsNoetherianRing (S K)) (krull : TwoGeneratorBound (S K)) :
    Two (equation c) (RingHom.ker (singSection c)) ∧
    ¬Three (equation c) (RingHom.ker (singSection c)) :=
  ⟨lower c (RingHom.ker_isPrime _) le_rfl,
    krull noeth _ _ (relY c) (relZ c) (RingHom.ker_isPrime _) (two_radical c)⟩

theorem normal (noeth : IsNoetherianRing (S K)) (regular : RegularParameter K)
    (cm : HypersurfaceCM K) (serre : Serre (S K)) :
    Normal (S K ⧸ equation c) :=
  serre noeth inferInstance _ (equation_proper c) (r_one c regular) (s_two c cm)

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
