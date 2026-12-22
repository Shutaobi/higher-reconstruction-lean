import HigherReconstruction.FIAssoc

/-!
# Finiteness of the associated primes needed for first-parameter choice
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

theorem ann_shift {J : Ideal S} {j t : S} (hj : j ∈ J) :
    ann J (j+t) = ann J t := by
  ext r
  rw [ann_mem,add_mul,ann_mem]
  have h := J.mul_mem_right r hj
  exact ⟨fun u => by simpa only [add_sub_cancel_left] using J.sub_mem u h,fun u => J.add_mem h u⟩

theorem ass_step {J : Ideal S} {a : S} (ha : (ann J a).IsPrime) :
    ass J ⊆ insert (ann J a) (ass (J ⊔ Ideal.span {a})) := by
  rintro _ ⟨hb,b,hj,rfl⟩
  let L := J ⊔ Ideal.span {a}
  by_cases h : ann L b ≤ ann J b
  · have he : ann L b = ann J b :=
      le_antisymm h (fun _ hu => Ideal.mem_sup_left (ann_mem.mp hu))
    have hn : b ∉ L := fun u => hj (by
      have z : 1 ∈ ann L b := ann_mem.mpr (by rwa [mul_one])
      simpa only [mul_one] using ann_mem.mp (h z))
    exact Set.mem_insert_of_mem _ ⟨hb,b,hn,he⟩
  obtain ⟨r,hr,hr'⟩ := Set.not_subset.mp h
  obtain ⟨j,hj',v,hv,he⟩ := Submodule.mem_sup.mp (ann_mem.mp hr)
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have ht : t ∉ ann J a := fun u => hr' (ann_mem.mpr (he ▸ J.add_mem hj' (ann_mem.mp u)))
  exact Set.mem_insert_iff.mpr (.inl (by
    rw [←ann_mul hb hr',←he,ann_shift hj',ann_mul ha ht]))

theorem ass_finite [IsNoetherianRing S] (J : Ideal S) : (ass J).Finite := by
  induction J using IsNoetherian.induction with | hgt I ih =>
  change Ideal S at I
  by_cases h : I = ⊤
  · subst I
    exact Set.finite_empty.subset (by rintro _ ⟨_,_,h,_⟩;exact (h Submodule.mem_top).elim)
  obtain ⟨_,⟨hp,a,ha,rfl⟩,_⟩ := extend_ann (1:S) (mt (Ideal.eq_top_iff_one _).mpr h)
  have hl : I < I ⊔ Ideal.span {a} :=
    lt_of_le_not_ge le_sup_left (fun e => ha (e (Ideal.mem_sup_right (Ideal.subset_span rfl))))
  exact ((ih _ hl).insert _).subset (ass_step hp)

#print axioms ass_finite
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

