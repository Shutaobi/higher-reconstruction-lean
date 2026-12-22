import HigherReconstruction.FMS2

/-!
# No third specialization over a nonzero equation off the closed point in dimension four
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime

theorem carry_three (p : Ideal S) [p.IsPrime] {q : Ideal S} (h : q ≤ p)
    (u : Three (⊥ : Ideal S) q) : Three ⊥ (q.map (into p)) := by
  obtain ⟨r,hr,hl,s,hs,hl',t,ht,_,hl''⟩ := u
  have h₁ := hl.le.trans h
  have h₂ := hl'.le.trans h₁
  have h₃ := hl''.le.trans h₂
  exact ⟨_,extension_prime p h₁,strict p h₁ hl,_,extension_prime p h₂,strict p h₂ hl',
    _,extension_prime p h₃,bot_le,strict p h₃ hl''⟩

variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]

theorem upper (sys : Parameters S (3+1)) (p : Ideal S) [p.IsPrime]
    (small : p < maximalIdeal S) {f : S} (hf : f ≠ 0) :
    ¬Three (Ideal.span {f}) p := by
  rintro ⟨q,hq,hl,h₂⟩
  have h₃ := carry_three p hl.le (deeper₂ hf h₂)
  letI := localPrime p (loc p)
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (loc p) p.primeCompl_le_nonZeroDivisors
  letI := noeth p.primeCompl
  let r := q.map (into p)
  letI : r.IsPrime := extension_prime p hl.le
  have hlt : r < maximalIdeal (loc p) := (strict p hl.le hl).trans_le (extended p).le
  letI := localPrime r (loc r)
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (loc r) r.primeCompl_le_nonZeroDivisors
  letI := noeth r.primeCompl
  obtain ⟨l,e,g,w⟩ := sys
  have b : Bound S (3+1) (S ⧸ maximalIdeal S) := by rw [←e];exact dimension l g w
  have b' := drop_prime (drop_prime b p small) r hlt
  exact (by decide : ¬3 ≤ 2) (pos_three b' (three_local r h₃))

#print axioms upper
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

