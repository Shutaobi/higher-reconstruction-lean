import HigherReconstruction.FMCuts

/-!
# The actual S₂ assertion for arbitrary nonzero formal hypersurfaces
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
variable [IsDomain S] {f : S}

theorem deeper {p : Ideal S} (hf : f ≠ 0) (h : One (Ideal.span {f}) p) : Two ⊥ p := by
  obtain ⟨q,hq,le,hl⟩ := h
  have h₀ : (⊥ : Ideal S) < q :=
    lt_of_le_not_ge bot_le (fun e => hf (e (le (Ideal.subset_span rfl))))
  exact ⟨q,hq,hl,_,Ideal.bot_prime,bot_le,h₀⟩

theorem deeper₂ {p : Ideal S} (hf : f ≠ 0) (h : Two (Ideal.span {f}) p) : Three ⊥ p := by
  obtain ⟨q,hq,hl,ho⟩ := h
  exact ⟨q,hq,hl,deeper hf ho⟩

variable [IsLocalRing S] [IsNoetherianRing S]

theorem second_condition {n : ℕ} (h : Parameters S n) (hf : f ≠ 0) :
    S2 (Ideal.span {f}) := by
  intro p hp _
  letI := localPrime p (loc p)
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (loc p) p.primeCompl_le_nonZeroDivisors
  letI := noeth p.primeCompl
  obtain ⟨l,_,gen,r⟩ := system_of_bound (local_residue p h)
  have sys : Parameters (loc p) l.length := ⟨l,rfl,gen,r⟩
  have b : Bound (loc p) l.length ((loc p) ⧸ maximalIdeal (loc p)) := dimension l gen r
  have nz : into p f ≠ 0 := by
    intro he
    apply hf
    apply IsLocalization.injective (loc p) p.primeCompl_le_nonZeroDivisors
    rw [map_zero]
    exact he
  let I := Ideal.span {f}
  have eq : I.map (into p) = Ideal.span {into p f} := by
    unfold I
    rw [Ideal.map_span,Set.image_singleton]
  have choose (le : 2 ≤ l.length) : ∃ a ∈ p, NZ (I.map (into p)) (into p a) :=
    numerator p I (eq.symm ▸ first_socle sys le nz)
  constructor
  · intro ho
    obtain ⟨a,ha,hn⟩ := choose (pos_two b (two_local p (deeper hf ho)))
    exact ⟨a,ha,descend_nz p hn⟩
  · intro ht
    have le := pos_three b (three_local p (deeper₂ hf ht))
    obtain ⟨a,ha,hn⟩ := choose (Nat.le_trans (by decide : 2 ≤ 3) le)
    have h₂ : ZeroSocle ((addOne I a).map (into p)) := by
      rw [addOne,Ideal.map_sup,eq,Ideal.map_span,Set.image_singleton]
      rw [eq] at hn
      exact next_socle sys le nz hn
    obtain ⟨z,hz,hn'⟩ := numerator p (addOne I a) h₂
    exact ⟨a,ha,z,hz,descend_nz p hn,descend_nz p hn'⟩

#print axioms second_condition
end Prime

theorem hypersurfaceCM (K : Type*) [Field K] : HypersurfaceCM K := by
  letI := ambient_noetherian K
  letI : IsDomain (MvPowerSeries V K) := NoZeroDivisors.to_isDomain _
  exact fun _ hf _ => Prime.second_condition (disk_system K) hf

#print axioms hypersurfaceCM
end HigherReconstruction.D5Contact.Formal.Geometry.Height

