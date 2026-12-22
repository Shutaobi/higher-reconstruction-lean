import HigherReconstruction.D5GeoCompletedChartColumnAction
import HigherReconstruction.PeifferAdjoinCompare

/-! On an actual marked smooth chart, the original h-adjoined words
differentiate to a scalar denominator which is a unit on the open chart.
No chart or global comparison is reconstructed by this lemma. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column

open GenericDoubleRoot Singular
universe u

private theorem originalWordOfThrough {k R Λ : Type u} [Field k] [CommRing R]
    [Ring Λ] [Algebra k Λ] [Algebra R Λ] (W : HAdjoin.Data k Λ)
    (x : Λ) (hx : x ∈ through R W.e) : ∃ w : W.words.U, W.words.d₁ w = x := by
  have he : W.e * W.e = W.e := W.words.he
  refine Submodule.span_induction (p := fun z _ => ∃ w : W.words.U, W.words.d₁ w = z)
    ?_ ⟨0,map_zero _⟩ ?_ ?_ hx
  · rintro _ ⟨a,b,rfl⟩
    have ha : (a * W.e) * W.e = a * W.e := by rw [mul_assoc,he]
    have hb : W.e * (W.e * b) = W.e * b := by rw [← mul_assoc,he]
    refine ⟨W.words.word (a * W.e) (W.e * b),?_⟩
    rw [W.words.d₁_word _ _ ha hb,← mul_assoc,ha]
  · rintro a b _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add,hx,hy]⟩
  · rintro s x _ ⟨w,hw⟩
    exact ⟨W.words.l (algebraMap R Λ s) w,by rw [W.words.left₁,hw,Algebra.smul_def]⟩

theorem originalChartWordBoundary {k Λ : Type u} [Field k] {c : k} [Ring Λ]
    [Algebra k Λ] [Algebra (Local.BaseRing c) Λ] (W : HAdjoin.Data k Λ)
    (chart : SmoothChart c W.e) (p : Ideal (Local.BaseRing c)) [p.IsPrime]
    (hp : Zariski.smooth c p) :
    ∃ s : p.primeCompl, ∃ b : W.Q,
      b ∈ W.piece 1 ∧ W.d b = W.i ((s : Local.BaseRing c) • (1 : Λ)) := by
  obtain ⟨n,j,f,hf,he⟩ := chart p hp
  letI := hf
  obtain ⟨s,hs⟩ := matrix_full p.primeCompl f W.e j he
  obtain ⟨w,hw⟩ := originalWordOfThrough (R:=Local.BaseRing c) W _ hs
  exact ⟨s,W.in1 w,W.mem_in1 w,by rw [W.d_in1,hw]⟩

#print axioms originalChartWordBoundary
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
