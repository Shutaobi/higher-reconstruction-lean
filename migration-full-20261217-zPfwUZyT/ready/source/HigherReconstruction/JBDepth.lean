import HigherReconstruction.D5GeoSerre
import HigherReconstruction.GMSummand

/-!
# Descending one prime below a regular cut
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

open FiniteQuotient.Recognition.Periodic.Depth

/-- P contains the whole sequence. Peel off its last regular element
by finding a strictly smaller prime containing the other entries.
The ambient ring here need not be local, Noetherian or a domain. -/
theorem below (P : Ideal R) (hp : P.IsPrime) {x : R} {l : List R}
    (r : Weak R (x::l)) (le : ideal (x::l) ≤ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q < P ∧ ideal l ≤ Q := by
  rw [ideal,sup_le_iff,Ideal.span_singleton_le_iff_mem] at le
  rw [Weak] at r
  have avoid (s : R) (hs : s ∉ P) (n : ℕ) : s*x^n ∉ ideal l := by
    induction n with
    | zero => rw [pow_zero,mul_one]; exact fun h => hs (le.1 h)
    | succ n ih =>
      intro h
      apply ih
      rw [pow_succ,←mul_assoc,mul_comm _ x] at h
      have a := r.2 (s*x^n)
      rw [scalar,smul_eq_mul] at a
      exact a h
  let S := P.primeCompl ⊔ Submonoid.powers x
  have disj : Disjoint (ideal l : Set R) (S : Set R) := by
    apply Set.disjoint_left.mpr
    intro a ha e
    obtain ⟨s,hs,_,⟨n,rfl⟩,rfl⟩ := Submonoid.mem_sup.mp e
    exact avoid s hs n ha
  obtain ⟨Q,hQ,e,t⟩ := Ideal.exists_le_prime_disjoint _ _ disj
  have f : Q ≤ P := by
    intro y hy
    by_contra ny
    exact Set.disjoint_left.mp t hy (show y ∈ S from
      (le_sup_left : P.primeCompl ≤ S) ny)
  refine ⟨Q,hQ,lt_of_le_not_ge f (fun h => ?_),e⟩
  exact Set.disjoint_left.mp t (h le.2)
    (show x ∈ S from (le_sup_right : Submonoid.powers x ≤ S) (Submonoid.mem_powers x))

#print axioms below
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

