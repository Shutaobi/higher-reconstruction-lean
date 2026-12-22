import D5GeoKMActualAmbientDeterminant
import HigherReconstruction.D5GeoSupport

/-! Apply the original formal-power-series partials to the lifted K–M
matrix identity. This is an ideal containment in the ambient ring, not
a differentiation of the zero relation in the hypersurface quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] [CharZero K]

def kmAmbientEntryIdeal (k : K) (i : {a : K // a^2 = -1}) : Ideal (S K) :=
  let d := kmAmbientSide k i
  Ideal.span ({d.a,d.b,d.c,d.e} : Set (S K))

private theorem kmAmbientEntries_mem (k : K) (i : {a : K // a^2 = -1}) :
    let d := kmAmbientSide k i
    let I := kmAmbientEntryIdeal k i
    d.a ∈ I ∧ d.b ∈ I ∧ d.c ∈ I ∧ d.e ∈ I := by
  dsimp only [kmAmbientEntryIdeal]
  exact ⟨Ideal.subset_span (by simp),Ideal.subset_span (by simp),
    Ideal.subset_span (by simp),Ideal.subset_span (by simp)⟩

private theorem kmDeriv_neg (v : V) (f : S K) : deriv v (-f) = -deriv v f := by
  have hz : deriv v (0 : S K) = 0 := by
    simpa only [map_zero] using (deriv_C v (0 : K))
  rw [← zero_sub f,Leading.series_deriv_sub,hz,zero_sub]

private theorem kmDeriv_mul_mem (v : V) (I : Ideal (S K)) {f g : S K}
    (hf : f ∈ I) (hg : g ∈ I) : deriv v (f*g) ∈ I := by
  rw [deriv_mul]
  exact I.add_mem (Ideal.mul_mem_left I (deriv v f) hg)
    (Ideal.mul_mem_right I (deriv v g) hf)

theorem kmAmbientH_mem (k : K) (i : {a : K // a^2 = -1}) :
    H_c k ∈ kmAmbientEntryIdeal k i := by
  let d := kmAmbientSide k i
  let I := kmAmbientEntryIdeal k i
  obtain ⟨ha,hb,_,_⟩ := kmAmbientEntries_mem k i
  have h : d.a*d.c+d.b*d.e ∈ I :=
    I.add_mem (Ideal.mul_mem_right I d.c ha) (Ideal.mul_mem_right I d.e hb)
  have hdet : d.a*d.c+d.b*d.e = -H_c k := kmAmbientDeterminant k i
  have h' := I.neg_mem h
  rw [hdet,neg_neg] at h'
  exact h'

theorem kmAmbientDeriv_mem (k : K) (i : {a : K // a^2 = -1}) (v : V) :
    deriv v (H_c k) ∈ kmAmbientEntryIdeal k i := by
  let d := kmAmbientSide k i
  let I := kmAmbientEntryIdeal k i
  obtain ⟨ha,hb,hc,he⟩ := kmAmbientEntries_mem k i
  have h : deriv v (d.a*d.c+d.b*d.e) ∈ I := by
    rw [deriv_add]
    exact I.add_mem (kmDeriv_mul_mem v I ha hc) (kmDeriv_mul_mem v I hb he)
  have hdet : d.a*d.c+d.b*d.e = -H_c k := kmAmbientDeterminant k i
  have h' := I.neg_mem h
  rw [hdet,kmDeriv_neg,neg_neg] at h'
  exact h'

theorem kmAbsolute_le_ambientEntries (k : K) (i : {a : K // a^2 = -1}) :
    Section.absolute k ≤ kmAmbientEntryIdeal k i := by
  rw [Section.absolute,Section.relative,sup_le_iff,Ideal.span_le,Ideal.span_le]
  constructor
  · intro f h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact kmAmbientH_mem k i
    all_goals exact kmAmbientDeriv_mem k i _
  · intro f h
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ kmAmbientDeriv_mem k i V.t

#print axioms kmAmbientH_mem
#print axioms kmAmbientDeriv_mem
#print axioms kmAbsolute_le_ambientEntries
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
