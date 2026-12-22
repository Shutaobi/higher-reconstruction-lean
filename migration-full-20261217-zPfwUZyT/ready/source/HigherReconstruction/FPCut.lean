import HigherReconstruction.FPHalt
import HigherReconstruction.D5GeoPathSplit

/-!
# Cofinality of the joint path filtration and the central I-adic filtration
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



theorem strip_level (a : Edge) {x : Paths R} {m : ℕ}
    (hx : x ∈ level I (m+1)) : lstrip a x ∈ level I m := by
  intro v s
  change (if v = src (rev a) then coeff (R:=R) (src a) (a::s) x else 0) ∈ I ^ (m - s.length)
  split
  · simpa only [List.length_cons,Nat.add_sub_add_right] using hx (src a) (a::s)
  · exact Ideal.zero_mem _

variable (D : Diagram b S) (f : Paths R →ₐ[R] S)
  (fa : ∀ a, f (arrow a) = D.X a) {n : ℕ}
  (hz : ∀ r ∈ I^n, algebraMap R S r = 0)
include fa hz

theorem high {m : ℕ} {u : S} (hu : Halt D m u)
    {x : Paths R} (hx : x ∈ level I (m+n)) : u * f x = 0 := by
  induction m generalizing u x with
  | zero => rw [Halt] at hu;rw [hu,zero_mul]
  | succ m ih =>
    rw [Nat.succ_add] at hx
    have h := congrArg f (decomposition x)
    simp only [map_add,map_sum,map_smul,map_mul,fa] at h
    rw [h,mul_add,Finset.mul_sum,Finset.mul_sum]
    refine (congrArg₂ (fun x y : S => x + y) (show _ = 0 from ?_) (show _ = 0 from ?_)).trans (zero_add _)
    · apply Finset.sum_eq_zero
      intro i _
      have hi : coeff (R:=R) i [] x ∈ I^n := Ideal.pow_le_pow_right (show n ≤ m+n+1 - ([] : List Edge).length by simp only [List.length_nil,Nat.sub_zero];omega) (hx i [])
      rw [Algebra.smul_def,hz _ hi,zero_mul,mul_zero]
    · apply Finset.sum_eq_zero
      intro a _
      rw [←mul_assoc]
      exact ih (follow hu a) (strip_level a hx)

theorem kill_level (hb : ∀ i, b i ∈ I)
    {x : Paths R} (hx : x ∈ level I (13*n)) : f x = 0 := by
  rw [show 13*n = 12*n+n by omega] at hx
  simpa only [one_mul] using high D f fa hz (halt_of_zero D hb n hz) hx

omit fa hz in
theorem cut_le (hb : ∀ i, b i ∈ I) (n : ℕ) :
    cut I b (13*n) ≤ I^n • (⊤ : Submodule R (A I b)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (mem_cut _ _ _ _).mp hx
  rw [←mem_scalar,←reduce_zero]
  exact kill_level (under (diagram I b) (reduce (I^n) (A I b)))
    ((reduce (I^n) (A I b)).comp (π I b)) (fun _ => rfl) (fun _ hr => scalar_zero _ hr) hb hy

omit fa hz in
theorem scalar_le_cut (I : Ideal R) (b : Weyl.Vec R) (n : ℕ) :
    I^n • (⊤ : Submodule R (A I b)) ≤ cut I b n :=
  Submodule.smul_le.mpr fun _ hr x _ => in_cut_scalar hr x

#print axioms kill_level
#print axioms cut_le
#print axioms scalar_le_cut
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

