import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorInteriorArity21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugment21V2

/-! The actual augmentation chain equality in arity at least two.
No term of the same ordered exterior differential can reach arity
zero in one step. This uses the literal two outer selection views,
not the integer degree of a differential term. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftOuter_arity21 {n : ℤ} (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (h : f ∈ nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i) :
    nativeKellerMixedBarInteriorArity21 i.inner ≤ nativeKellerMixedBarInteriorArity21 f.target.inner+1 := by
  rcases i with ⟨b₀,a₂,⟨c,d,v,m,u⟩,j,r,e⟩
  cases v with
  | nil =>
    change f ∈ ([] : List _) at h
    simp at h
  | @cons a₁ a₂ p v =>
    let I : NativeGraphKellerIndex21 b₀ _ := ⟨c,d,v,m,u⟩
    change f ∈ [nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b I j p r e] at h
    rw [List.mem_singleton] at h
    subst f
    change (nativeHochLength31 v+1)+nativeHochLength31 u ≤
      nativeHochLength31 v+nativeHochLength31 u+1
    omega

private theorem totalRightOuterFromView_arity21 {n : ℤ} {c a₁ : S} {b₀ d : T}
    (v : NativeHochShape31 S c a₁) (u : NativeHochShape31 T b₀ d) (m : ℤ)
    (view : NativeHochLastView21 b₀ u) (j r : ℤ) :
    ∀ (e : nativeKellerMixedBarExteriorDegree21 (⟨c,d,v,m,u⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n)
      (f : NativeKellerMixedBarExteriorTotalFace21 F a b n ⟨b₀,a₁,⟨c,d,v,m,u⟩,j,r,e⟩),
      f ∈ nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n ⟨b₀,a₁,⟨c,d,v,m,u⟩,j,r,e⟩ →
      nativeKellerMixedBarInteriorArity21 (⟨c,d,v,m,u⟩ : NativeGraphKellerIndex21 b₀ a₁) ≤
        nativeKellerMixedBarInteriorArity21 f.target.inner+1 := by
  cases view with
  | nil =>
    intro e f h
    change f ∈ ([] : List _) at h
    simp at h
  | last u p =>
    intro e f h
    let I : NativeGraphKellerIndex21 _ a₁ := ⟨c,_,v,m,u⟩
    have hf : f ∈ [nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e] := by
      rw [← nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I b₀ j p r e]
      exact h
    rw [List.mem_singleton] at hf
    subst f
    change nativeHochLength31 v+nativeHochLength31 (nativeHochShapeAppend31 u (.cons p (.nil b₀))) ≤
      nativeHochLength31 v+nativeHochLength31 u+1
    rw [nativeKellerBarLastAppend_length21]
    omega

theorem nativeKellerMixedBarExteriorTotalFaces_arity21 {n : ℤ}
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (hf : f ∈ nativeKellerMixedBarExteriorTotalFaces21 F a b n i) :
    nativeKellerMixedBarInteriorArity21 i.inner ≤ nativeKellerMixedBarInteriorArity21 f.target.inner+1 := by
  simp only [nativeKellerMixedBarExteriorTotalFaces21,List.mem_cons,List.mem_append] at hf
  rcases hf with rfl | hTail
  · change nativeKellerMixedBarInteriorArity21 i.inner ≤ nativeKellerMixedBarInteriorArity21 i.inner+1
    omega
  · rcases hTail with hRest | hLast
    · rcases hRest with hLI | hR
      · rcases hLI with hL | hI
        · exact totalLeftOuter_arity21 F a b i f hL
        · change f ∈ (nativeKellerMixedInternalFaces21 F i.inner).map
            (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i) at hI
          obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hI
          exact nativeKellerMixedInternalFaces_arity21 F i.inner g hg
      · rcases i with ⟨b₀,a₁,⟨c,d,v,m,u⟩,j,r,e⟩
        exact totalRightOuterFromView_arity21 F a b v u m (nativeHochLastView21 u) j r e f hR
    · rcases hLast with rfl | hEmpty
      · change nativeKellerMixedBarInteriorArity21 i.inner ≤ nativeKellerMixedBarInteriorArity21 i.inner+1
        omega
      · cases hEmpty

theorem nativeKellerMixedBarExteriorTotalAugment_put_arityPos21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (hi : 0 < nativeKellerMixedBarInteriorArity21 i.inner)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalAugment21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)=0 := by
  have hz : nativeKellerMixedBarExteriorTotalZeroProjectCell21 F a b n i=0 := by
    rcases i with ⟨b₀,a₁,⟨c,d,v,m,u⟩,j,r,e⟩
    cases v with
    | nil =>
      cases u with
      | nil =>
        change (0 : ℕ) < 0+0 at hi
        omega
      | cons _ _ => rfl
    | cons _ _ => rfl
  change nativeKellerMixedBarZeroAug21 F a b n
    (nativeKellerMixedBarExteriorTotalZeroProject21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x))=0
  rw [nativeKellerMixedBarExteriorTotalZeroProject_put21,hz,LinearMap.zero_apply,map_zero]

theorem nativeKellerMixedBarExteriorTotalAugmentD_high_put21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (hi : 1 < nativeKellerMixedBarInteriorArity21 i.inner)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      (M.hom b (F.obj a)).d n
        (nativeKellerMixedBarExteriorTotalAugment21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) := by
  let aug := nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
  let read := fun G : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b G
  have hSum (ls : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i)) :
      (∀ f ∈ ls, aug (read f x)=0) → aug ((ls.map read).sum x)=0 := by
    induction ls with
    | nil =>
      intro _
      simp only [List.map_nil,List.sum_nil,LinearMap.zero_apply,map_zero]
    | cons f ls ih =>
      intro h
      have hf := h f (List.mem_cons.mpr (Or.inl rfl))
      have ht := ih (fun g hg => h g (List.mem_cons.mpr (Or.inr hg)))
      simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,map_add,hf,ht,add_zero]
  have hFaces (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
      (hf : f ∈ nativeKellerMixedBarExteriorTotalFaces21 F a b n i) : aug (read f x)=0 := by
    have hLen := nativeKellerMixedBarExteriorTotalFaces_arity21 F a b i f hf
    have hPos : 0<nativeKellerMixedBarInteriorArity21 f.target.inner := by omega
    exact nativeKellerMixedBarExteriorTotalAugment_put_arityPos21 F a b (n+1) f.target hPos (f.linear x)
  have hi₀ : 0<nativeKellerMixedBarInteriorArity21 i.inner := by omega
  rw [nativeKellerMixedBarExteriorTotalD_put21,
    nativeKellerMixedBarExteriorTotalAugment_put_arityPos21 F a b n i hi₀ x,map_zero]
  exact hSum _ hFaces

#print axioms nativeKellerMixedBarExteriorTotalFaces_arity21
#print axioms nativeKellerMixedBarExteriorTotalAugment_put_arityPos21
#print axioms nativeKellerMixedBarExteriorTotalAugmentD_high_put21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
