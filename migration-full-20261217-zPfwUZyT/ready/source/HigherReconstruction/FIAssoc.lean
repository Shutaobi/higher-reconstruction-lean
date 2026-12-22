import HigherReconstruction.FGCompare

/-!
# Associated primes of cyclic modules: maximal annihilators
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
def ann (J : Ideal S) (a : S) : Ideal S := Submodule.comap (LinearMap.lsmul S S a) J

theorem ann_mem {J : Ideal S} {a r : S} : r ∈ ann J a ↔ a*r ∈ J := Iff.rfl

theorem ann_mul {a r : S} {J : Ideal S} (hp : (ann J a).IsPrime)
    (hr : r ∉ ann J a) : ann J (a*r) = ann J a := by
  ext u
  rw [ann_mem,mul_assoc,←ann_mem]
  exact ⟨fun h => (hp.mem_or_mem h).resolve_left hr,fun h => Ideal.mul_mem_left _ r h⟩

def ass (J : Ideal S) : Set (Ideal S) :=
  {P | P.IsPrime ∧ ∃ a : S, a ∉ J ∧ ann J a = P}

theorem extend_ann [IsNoetherianRing S] {J : Ideal S} (a : S) (ha : a ∉ J) :
    ∃ P ∈ ass J, ann J a ≤ P := by
  suffices ∀ K : Ideal S, (∃ x : S, x ∉ J ∧ ann J x = K) → ∃ P ∈ ass J, K ≤ P from
    this _ ⟨a,ha,rfl⟩
  intro K
  induction K using IsNoetherian.induction with | hgt K ih =>
  change Ideal S at K
  rintro ⟨b,hb,rfl⟩
  by_cases h : (ann J b).IsPrime
  · exact ⟨_,⟨h,b,hb,rfl⟩,le_rfl⟩
  have hn : ann J b ≠ ⊤ := by
    intro ht
    exact hb (by simpa only [mul_one] using
      (ann_mem.mp ((Ideal.eq_top_iff_one _).mp ht)))
  obtain ⟨x,hx,y,hy,hxy⟩ := (Ideal.not_isPrime_iff.mp h).resolve_left hn
  have hl : ann J b < ann J (b*x) := by
    refine lt_of_le_not_ge (fun u hu => ?_) (fun hu => hy (hu ?_))
    · exact ann_mem.mpr (by rw [mul_right_comm];exact J.mul_mem_right _ (ann_mem.mp hu))
    · exact ann_mem.mpr (by rw [mul_assoc];exact ann_mem.mp hxy)
  obtain ⟨P,hP,hp⟩ := ih _ hl ⟨_,hx,rfl⟩
  exact ⟨P,hP,hl.le.trans hp⟩

#print axioms extend_ann
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

