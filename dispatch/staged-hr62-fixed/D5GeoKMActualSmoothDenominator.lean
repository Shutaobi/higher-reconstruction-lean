import D5GeoKMActualAmbientJacobian
import HigherReconstruction.GGZariski

/-! A point of the actual absolute smooth locus lies on at least one
of the original four base opens: D(b), D(c) from the first chart, or
D(a), D(e) from its reciprocal chart. This only chooses a denominator;
no assertion about the global scheme or its endomorphism ring is made. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem kmSmooth_hasActualDenominator (k : K) (i : {a : K // a^2 = -1})
    (p : Ideal (Local.BaseRing k)) (hs : Moment.Transfer.Zariski.smooth k p) :
    let d := actual k i
    d.b ∉ p ∨ d.c ∉ p ∨ d.rev.b ∉ p ∨ d.rev.c ∉ p := by
  let q : S K →+* Local.BaseRing k := Ideal.Quotient.mk (Local.equation k)
  let e := kmAmbientSide k i
  let d := actual k i
  have hread : (⟨q e.a,q e.b,q e.c,q e.e⟩ : Side (Local.BaseRing k)) = d :=
    kmAmbientSide_readback k i
  have qa : q e.a = d.a := congrArg (fun v : Side (Local.BaseRing k) => v.a) hread
  have qb : q e.b = d.b := congrArg (fun v : Side (Local.BaseRing k) => v.b) hread
  have qc : q e.c = d.c := congrArg (fun v : Side (Local.BaseRing k) => v.c) hread
  have qe : q e.e = d.e := congrArg (fun v : Side (Local.BaseRing k) => v.e) hread
  change ¬ Section.absolute k ≤ p.comap q at hs
  have incompatible (ha : d.a ∈ p) (hb : d.b ∈ p) (hc : d.c ∈ p) (he : d.e ∈ p) :
      False := by
    apply hs
    refine (kmAbsolute_le_ambientEntries k i).trans ?_
    change Ideal.span ({e.a,e.b,e.c,e.e} : Set (S K)) ≤ p.comap q
    refine Ideal.span_le.mpr ?_
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · change q e.a ∈ p
      exact qa.symm ▸ ha
    · change q e.b ∈ p
      exact qb.symm ▸ hb
    · change q e.c ∈ p
      exact qc.symm ▸ hc
    · change q e.e ∈ p
      exact qe.symm ▸ he
  change d.b ∉ p ∨ d.c ∉ p ∨ d.a ∉ p ∨ d.e ∉ p
  by_cases hb : d.b ∈ p
  · by_cases hc : d.c ∈ p
    · by_cases ha : d.a ∈ p
      · by_cases he : d.e ∈ p
        · exact (incompatible ha hb hc he).elim
        · exact Or.inr (Or.inr (Or.inr he))
      · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inl hc)
  · exact Or.inl hb

theorem kmSmooth_selectsActualChart (k : K) (i : {a : K // a^2 = -1})
    (p : Ideal (Local.BaseRing k)) (hs : Moment.Transfer.Zariski.smooth k p) :
    ∃ d : Side (Local.BaseRing k),
      (d = actual k i ∨ d = (actual k i).rev) ∧ (d.b ∉ p ∨ d.c ∉ p) := by
  rcases kmSmooth_hasActualDenominator k i p hs with h | h | h | h
  · exact ⟨actual k i,Or.inl rfl,Or.inl h⟩
  · exact ⟨actual k i,Or.inl rfl,Or.inr h⟩
  · exact ⟨(actual k i).rev,Or.inr rfl,Or.inl h⟩
  · exact ⟨(actual k i).rev,Or.inr rfl,Or.inr h⟩

#print axioms kmSmooth_hasActualDenominator
#print axioms kmSmooth_selectsActualChart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
