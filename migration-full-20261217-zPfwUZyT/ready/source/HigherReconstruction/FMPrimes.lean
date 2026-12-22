import HigherReconstruction.FLParameter

/-!
# Prime flags extend to the local ring with strict inequalities
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
variable (p : Ideal S) [p.IsPrime] {q : Ideal S} [hq : q.IsPrime]

theorem at_prime (h : q ≤ p) (x : S) : into p x ∈ q.map (into p) ↔ x ∈ q := by
  rw [mem]
  refine ⟨?_,fun hx => ⟨1,(inferInstance : p.IsPrime).one_notMem,by rw [one_mul];exact hx⟩⟩
  rintro ⟨s,hs,he⟩
  exact (hq.mem_or_mem he).resolve_left (mt (fun hx => h hx) hs)

theorem extension_prime (h : q ≤ p) : (q.map (into p)).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    exact fun h₁ => hq.one_notMem ((at_prime p h 1).mp (by rwa [map_one]))
  · intro a b he
    obtain ⟨⟨x,s⟩,hx⟩ := IsLocalizedModule.surj p.primeCompl (Algebra.linearMap S (loc p)) a
    obtain ⟨⟨y,t⟩,hy⟩ := IsLocalizedModule.surj p.primeCompl (Algebra.linearMap S (loc p)) b
    have fx : into p s * a = into p x := by rw [into,←Algebra.smul_def];exact hx
    have fy : into p t * b = into p y := by rw [into,←Algebra.smul_def];exact hy
    have hm : into p (x*y) ∈ q.map (into p) := by
      rw [map_mul,←fx,←fy,mul_mul_mul_comm]
      exact Ideal.mul_mem_left _ _ he
    rcases hq.mem_or_mem ((at_prime p h _).mp hm) with ex|ey
    · left
      obtain ⟨u,hu⟩ := (IsLocalization.map_units (loc p) s).exists_left_inv
      change u * into p s = 1 at hu
      have z := (q.map (into p)).mul_mem_left u ((at_prime p h _).mpr ex)
      rwa [←fx,←mul_assoc,hu,one_mul] at z
    · right
      obtain ⟨u,hu⟩ := (IsLocalization.map_units (loc p) t).exists_left_inv
      change u * into p t = 1 at hu
      have z := (q.map (into p)).mul_mem_left u ((at_prime p h _).mpr ey)
      rwa [←fy,←mul_assoc,hu,one_mul] at z

theorem strict {r : Ideal S} (le : q ≤ p) (lt : q < r) :
    q.map (into p) < r.map (into p) := by
  refine lt_of_le_not_ge (Ideal.map_mono lt.le) (fun h => lt.not_ge (fun x hx => ?_))
  exact (at_prime p le x).mp (h (Ideal.mem_map_of_mem _ hx))

variable [IsLocalRing (loc p)]

theorem one_local (h : One (⊥ : Ideal S) p) : One ⊥ (maximalIdeal (loc p)) := by
  obtain ⟨q,hq,_,hl⟩ := h
  exact ⟨_,extension_prime p hl.le,bot_le,(strict p hl.le hl).trans_le (extended p).le⟩

theorem two_local (h : Two (⊥ : Ideal S) p) : Two ⊥ (maximalIdeal (loc p)) := by
  obtain ⟨q,hq,hl,r,hr,_,hl'⟩ := h
  exact ⟨_,extension_prime p hl.le,(strict p hl.le hl).trans_le (extended p).le,
    _,extension_prime p (hl'.le.trans hl.le),bot_le,strict p (hl'.le.trans hl.le) hl'⟩

theorem three_local (h : Three (⊥ : Ideal S) p) : Three ⊥ (maximalIdeal (loc p)) := by
  obtain ⟨q,hq,hl,r,hr,hl',s,hs,_,hl''⟩ := h
  have h₁ := hl'.le.trans hl.le
  have h₂ := hl''.le.trans h₁
  exact ⟨_,extension_prime p hl.le,(strict p hl.le hl).trans_le (extended p).le,
    _,extension_prime p h₁,strict p h₁ hl',_,extension_prime p h₂,bot_le,strict p h₂ hl''⟩

#print axioms three_local
#print axioms extension_prime
#print axioms two_local
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

