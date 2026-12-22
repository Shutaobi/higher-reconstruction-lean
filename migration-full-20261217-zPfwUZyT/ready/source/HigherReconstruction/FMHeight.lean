import HigherReconstruction.FMPrimes

/-!
# Strict prime chains force the needed lower bounds on ambient depth
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]

theorem drop_prime {n : ℕ} (b : Bound S (n+1) (S ⧸ maximalIdeal S))
    (p : Ideal S) [hp : p.IsPrime] [IsLocalRing (loc p)] (hl : p < maximalIdeal S) :
    Bound (loc p) n ((loc p) ⧸ maximalIdeal (loc p)) := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hl.not_ge
  have inj : Function.Injective (fun z : S ⧸ p => x • z) := by
    intro a c he
    have nz : algebraMap S (S ⧸ p) x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
    dsimp only at he
    rw [←IsScalarTower.algebraMap_smul (S ⧸ p) x a,←IsScalarTower.algebraMap_smul (S ⧸ p) x c,
      smul_eq_mul,smul_eq_mul] at he
    exact mul_left_cancel₀ nz he
  let t := Cut.standard x inj
  letI := noeth p.primeCompl
  apply bound_congr (residueEquiv p) n
  apply local_bound p
  apply t.lower hx (fun e => hn (e ▸ p.zero_mem))
  exact bound_of_res (residue_to_finite (resolve_bound b))

omit [IsNoetherianRing S] [IsDomain S] in
theorem pos_one {n : ℕ} (b : Bound S n (S ⧸ maximalIdeal S))
    (h : One ⊥ (maximalIdeal S)) : 1 ≤ n := by
  cases n with
  | zero =>
    rw [Bound] at b
    obtain ⟨q,_,le,lt⟩ := h
    exact (lt.not_ge ((field_of_free b).le.trans le)).elim
  | succ _ => exact Nat.succ_pos _

theorem pos_two {n : ℕ} (b : Bound S n (S ⧸ maximalIdeal S))
    (h : Two ⊥ (maximalIdeal S)) : 2 ≤ n := by
  obtain ⟨p,hp,hl,ho⟩ := h
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ (pos_one b ⟨_,hp,bot_le,hl⟩)).elim
  | succ n =>
    letI := localPrime p (loc p)
    exact Nat.succ_le_succ (pos_one (drop_prime b p hl) (one_local p ho))

theorem pos_three {n : ℕ} (b : Bound S n (S ⧸ maximalIdeal S))
    (h : Three ⊥ (maximalIdeal S)) : 3 ≤ n := by
  obtain ⟨p,hp,hl,ho⟩ := h
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ (pos_one b ⟨_,hp,bot_le,hl⟩)).elim
  | succ n =>
    letI := localPrime p (loc p)
    letI := IsLocalization.isDomain_of_le_nonZeroDivisors (loc p) p.primeCompl_le_nonZeroDivisors
    letI := noeth p.primeCompl
    exact Nat.succ_le_succ (pos_two (drop_prime b p hl) (two_local p ho))

#print axioms drop_prime
#print axioms pos_three
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

