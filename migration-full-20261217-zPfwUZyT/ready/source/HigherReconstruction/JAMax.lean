import HigherReconstruction.D5GeoSerre

/-!
# The associated prime under P of a principal ideal, without prime decomposition
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

def ann (a y : R) : Ideal R where
  carrier := {x | a ∣ x * y}
  zero_mem' := by change a ∣ 0 * y; rw [zero_mul]; exact dvd_zero _
  add_mem' := by
    intro x z hx hz
    change a ∣ (x+z)*y
    rw [add_mul]
    exact dvd_add hx hz
  smul_mem' := by
    intro c x hx
    change a ∣ (c*x)*y
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hx _

theorem grow (a y b : R) : ann a y ≤ ann a (b*y) := by
  intro t ht
  change a ∣ t * (b*y)
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right ht _

variable [IsNoetherianRing R]
theorem choose_ann (P : Ideal R) (hp : P.IsPrime) {a : R} (ha : a ∈ P) :
    ∃ y, (ann a y).IsPrime ∧ ann a y ≤ P := by
  let Z : Set (Ideal R) := {I | ∃ y : R, ann a y = I ∧ I ≤ P}
  have start : ann a 1 ∈ Z := by
    refine ⟨1,rfl,?_⟩
    intro x h
    change a ∣ x*1 at h
    rw [mul_one] at h
    obtain ⟨z,rfl⟩ := h
    exact P.mul_mem_right _ ha
  obtain ⟨I,hI,hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) Z ⟨ann a 1,start⟩
  obtain ⟨y,rfl,le⟩ := hI
  have shrink (b : R) (hb : ann a (b*y) ≤ P) : ann a (b*y) ≤ ann a y :=
    (eq_of_le_of_not_lt (grow a y b) (hmax _ ⟨b*y,rfl,hb⟩)).ge
  have clear (t : R) (ht : t ∉ P) : ann a (t*y) ≤ ann a y := by
    refine shrink t (fun b h => ?_)
    have m : b*t ∈ P := le (show b*t ∈ ann a y from by
      change a ∣ b*t*y
      rw [mul_assoc]
      exact h)
    exact (hp.mem_or_mem m).resolve_right ht
  refine ⟨y,⟨fun h => hp.ne_top (top_le_iff.mp (h ▸ le)),?_⟩,le⟩
  intro b c h
  by_cases hc : c ∈ ann a y
  · exact Or.inr hc
  have inside : ann a (c*y) ≤ P := by
    intro t ht
    by_contra n
    apply hc
    apply clear t n
    change a ∣ c*(t*y)
    rw [mul_left_comm]
    exact ht
  left
  apply shrink c inside
  change a ∣ b*(c*y)
  rw [←mul_assoc]
  exact h

/-- The low-height hypothesis, phrased entirely in the original ring. -/
def Low (P : Ideal R) : Prop := ∀ Q : Ideal R, Q.IsPrime → Q < P → Q = ⊥

theorem annihilator (P : Ideal R) (hp : P.IsPrime) (low : Low P)
    {a : R} (ha : a ∈ P) (nz : a ≠ 0) : ∃ y, ann a y = P := by
  obtain ⟨y,p,le⟩ := choose_ann P hp ha
  refine ⟨y,eq_of_le_of_not_lt le (fun h => nz ?_)⟩
  have m : a ∈ ann a y := dvd_mul_right a y
  rw [low _ p h] at m
  exact (Submodule.mem_bot _).mp m

#print axioms choose_ann
#print axioms annihilator
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

