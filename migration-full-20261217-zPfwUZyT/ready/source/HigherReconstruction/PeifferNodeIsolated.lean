import HigherReconstruction.PeifferNodePerturbation

/-! # Closing the parameter direction by the support of h(s) -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Sing
open D5Contact.Formal.Geometry.Height SeriesRing PowerSeries Residual
universe u
variable {k : Type u} [Field k]

theorem drop_series {D R : Type u} [CommRing D] [CommRing R]
    (j : PowerSeries D →+* R) {p : Ideal R} (x : j X ∈ p)
    {f : PowerSeries D} (c : j (C (constantCoeff f)) ∈ p) : j f ∈ p := by
  have h : X ∣ f - C (constantCoeff f) := X_dvd_iff.mpr (by simp)
  obtain ⟨g,e⟩ := h
  apply (p.sub_mem_iff_left c).mp
  rw [← map_sub,e,map_mul]
  exact p.mul_mem_right _ x

def baseLine : O k →+* Ambient k := C.comp (C.comp C)

theorem parameter_mem {p : Ideal (Ambient k)} (hp : p.IsPrime)
    {h : O k} (ne : h ≠ 0) (mh : baseLine h ∈ p) : baseLine X ∈ p := by
  rcases Series.principal_or_zero (Ideal.span {h}) with g|⟨n,g⟩
  · exact (ne (Ideal.span_singleton_eq_bot.mp g)).elim
  have t : (X:O k)^n ∈ Ideal.span {h} := by rw [g]; exact Ideal.subset_span rfl
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp t
  apply hp.mem_of_pow_mem n
  rw [←map_pow,hy,map_mul]
  exact p.mul_mem_right _ mh

set_option maxHeartbeats 1200000 in
theorem origin_only {p q : Ideal (Ambient k)} (hq : q.IsPrime)
    (hu : C X ∈ p) (hv : C (C X) ∈ p) (hw : X ∈ p)
    (hs : C (C (C X)) ∈ p) : q ≤ p := by
  intro f hf
  have van : constantCoeff (constantCoeff (constantCoeff (constantCoeff f))) = 0 := by
    by_contra h
    have u := unit_of_head f (unit_of_head _ (unit_of_head _ (unit_of_head _
      (isUnit_iff_ne_zero.mpr h))))
    exact hq.ne_top (q.eq_top_of_isUnit_mem hf u)
  apply drop_series (RingHom.id _) hw (f:=f)
  apply drop_series C hu (f:=constantCoeff f)
  apply drop_series (C.comp C) hv (f:=constantCoeff (constantCoeff f))
  apply drop_series baseLine hs (f:=constantCoeff (constantCoeff (constantCoeff f)))
  rw [van,map_zero,map_zero]
  exact p.zero_mem

theorem zero_at_nonclosed [NeZero (2:k)] {p q : Ideal (Ambient k)}
    (hp : p.IsPrime) (hq : q.IsPrime) (lt : p < q) {h : O k}
    (eq : perturbed h ∈ p) (f : At p (p^2) (perturbed h)) : h = 0 := by
  obtain ⟨u,v,w,m⟩ := transverse_at h hp eq f
  by_contra ne
  exact lt.not_ge (origin_only hq u v w (parameter_mem hp ne m))

#print axioms parameter_mem
#print axioms origin_only
#print axioms zero_at_nonclosed
end HigherReconstruction.ResidueDual.Node.Sing

