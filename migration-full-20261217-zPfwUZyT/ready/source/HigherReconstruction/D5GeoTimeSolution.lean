import HigherReconstruction.D5GeoTimeUnique

/-! # The leading-term and cocentre hypotheses suffice for lifting -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered

variable {a b : Weyl.Vec (Base K)} {T : Z b} {f : Base K →+* Z b}

/-- The arbitrary small central change has no effect on the leading
    moment coefficients, not just the explicit change t-cz/2. -/
theorem higher_time (ht : TangentTime T) (hf : AtTime T f)
    (low : ∀ i, a i ∈ ideal K ^ 2) (same : defect a - defect b ∈ L K 3) :
    (stdD b).Evalue (f ∘ a) - toA b μ ∈ depth b 3 := by
  obtain ⟨C,hc,ha⟩ := pick ht (tangent_standard b)
  obtain ⟨hz,hs⟩ := C.atTime hc
  have eq : f = C.substitute b hz := AtTime.unique ht hf hs
  have v : C.action (defect a) - defect b ∈ L K 3 := by
    simpa only [sub_add_sub_cancel] using (L K 3).add_mem
      (C.triangular (n:=2) (defect_high a low)) same
  have w : C.evaluate b hz (defect a) ∈ depth b 3 := by
    refine (mem_cut _ _ _ _).mpr ⟨_,v,?_⟩
    rw [map_sub,(vanish _ _ _).mpr (le_closed _ _ (mem_rel _)),sub_zero];rfl
  have h : (fun j => toA b (C.U j)) = standard b := funext ha
  rw [defect,(C.evaluate b hz).map_sub,C.eval_moment,h,standard_moment,C.eval_diag,← eq] at w
  simpa only [neg_sub] using (depth b 3).neg_mem w

theorem align (ht : TangentTime T) (hf : AtTime T f)
    (low : ∀ i, a i ∈ ideal K ^ 2) (low' : ∀ i, b i ∈ ideal K ^ 2)
    (same : defect a - defect b ∈ L K 3)
    {U : Edge → Space b} (hu : Tangent b U)
    (hm : moment U = (stdD b).Evalue (f ∘ a)) :
    ∃ C : Change K, C.Compatible a b ∧ toA b C.T = (T:Space b) ∧
      ∀ j, toA b (C.U j) = U j := by
  obtain ⟨C,hc,ha⟩ := pick ht hu
  obtain ⟨hz,hs⟩ := C.atTime hc
  have eq := AtTime.unique ht hf hs
  refine ⟨C,⟨hz,?_,low,low',same⟩,hc,ha⟩
  rw [defect,(C.evaluate b hz).map_sub,C.eval_moment,C.eval_diag,funext ha,
    ← eq,hm,sub_self]

theorem compatible_change (ht : TangentTime T) (hf : AtTime T f)
    (low : ∀ i, a i ∈ ideal K ^ 2) (low' : ∀ i, b i ∈ ideal K ^ 2)
    {β : Weyl.Vec K} (ha : HasLeading a β) (hb : HasLeading b β)
    (nd : Weyl.momentE β ≠ 0) (trace : tr (ideal K) b ((stdD b).Evalue (f ∘ a)) = 0) :
    ∃ C : Change K, C.Compatible a b ∧ toA b C.T = (T:Space b) ∧
      Tangent b (fun j => toA b (C.U j)) := by
  have same := equal_defect ha hb
  obtain ⟨U,hu,hm⟩ := solve_moment low' hb nd _ (Diagram.proj_Evalue _ _) trace
    (higher_time ht hf low same)
  obtain ⟨C,g,ht',hu'⟩ := align ht hf low low' same hu hm
  exact ⟨C,g,ht',by rwa [funext hu']⟩


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
