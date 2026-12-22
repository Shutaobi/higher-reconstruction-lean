import HigherReconstruction.FLParameter

/-!
# Choosing local regular elements among numerators by prime avoidance
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime

def ZeroSocle [IsLocalRing S] (I : Ideal S) : Prop :=
  ∀ g : S, (∀ x ∈ maximalIdeal S, x*g ∈ I) → g ∈ I

theorem avoiding [IsLocalRing S] [IsNoetherianRing S] (I : Ideal S) (h : ZeroSocle I) :
    ∃ x ∈ maximalIdeal S, NZ I x := by
  let m := maximalIdeal S
  have hn : ¬((m : Set S) ⊆ ⋃ P ∈ ass I, (P : Set S)) := by
    intro hsub
    have hp : ∀ P ∈ ass I, P ≠ ⊤ → P ≠ ⊤ → (id P).IsPrime := fun _ ht _ _ => ht.1
    obtain ⟨P,⟨_,a,ha,rfl⟩,le⟩ :=
      (Ideal.subset_union_prime_finite (I:=m) (ass_finite I) _ _ hp).mp hsub
    exact ha (h a (fun x hx => by rw [mul_comm];exact ann_mem.mp (le hx)))
  obtain ⟨x,hx,ho⟩ := Set.not_subset.mp hn
  refine ⟨x,hx,fun z hz => ?_⟩
  by_contra he
  obtain ⟨P,hP,hl⟩ := extend_ann (J:=I) z he
  exact ho (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
    ⟨hP,hl (ann_mem.mpr (by rw [mul_comm];exact hz))⟩⟩)

variable (p : Ideal S) [p.IsPrime]

theorem descend_nz {I : Ideal S} {a : S} (h : NZ (I.map (into p)) (into p a)) :
    LocalNZ p I a := by
  intro g hg
  rw [←mem,map_mul] at hg
  rw [←mem]
  exact h _ hg

theorem numerator [IsLocalRing (loc p)] [IsNoetherianRing S] (I : Ideal S)
    (h : ZeroSocle (I.map (into p))) :
    ∃ a ∈ p, NZ (I.map (into p)) (into p a) := by
  letI := noeth p.primeCompl
  obtain ⟨z,hz,hn⟩ := avoiding _ h
  obtain ⟨⟨a,s⟩,he⟩ := IsLocalizedModule.surj p.primeCompl (Algebra.linearMap S (loc p)) z
  have e : into p s * z = into p a := by rw [into,←Algebra.smul_def];exact he
  refine ⟨a,(contracted p _).mp (e ▸ (maximalIdeal (loc p)).mul_mem_left _ hz),fun g hg => ?_⟩
  obtain ⟨r,hr⟩ := (IsLocalization.map_units (loc p) s).exists_left_inv
  change r * into p s = 1 at hr
  have u := (I.map (into p)).mul_mem_left r hg
  rw [←e,←mul_assoc,←mul_assoc,hr,one_mul] at u
  exact hn _ u

#print axioms avoiding
#print axioms numerator
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

