import HigherReconstruction.FASequence

/-! Change the middle object in two exact rows with the same
source. The previous forward quotient comparison is retained.
One reverse extension determines the reverse quotient map;
both defects factor through the very middle of their own row. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

universe u
variable {R A J J' S S' : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup J] [Module R J]
  [AddCommGroup J'] [Module R J'] [AddCommGroup S] [Module R S]
  [AddCommGroup S'] [Module R S']

private theorem quotientRoundtrip_factorsThroughMiddle21
    (src : Slice R A J S) (dst : Slice R A J' S')
    (u₀ : J →ₗ[R] J') (v₀ : J' →ₗ[R] J)
    (α : S →ₗ[R] S') (β : S' →ₗ[R] S)
    (hu : ∀ x, u₀ (src.i x) = dst.i x) (hv : ∀ x, v₀ (dst.i x) = src.i x)
    (hα : ∀ z, α (src.p z) = dst.p (u₀ z))
    (hβ : ∀ z, β (dst.p z) = src.p (v₀ z)) :
    ∃ t : S →ₗ[R] J, β.comp α - LinearMap.id = src.p.comp t := by
  let w : J →ₗ[R] J := v₀.comp u₀ - LinearMap.id
  have hw (x : A) : w (src.i x) = 0 := by
    change v₀ (u₀ (src.i x)) - src.i x = 0
    rw [hu x,hv x,sub_self]
  obtain ⟨t,ht⟩ := src.descend w hw
  refine ⟨t,LinearMap.ext ?_⟩
  intro y
  obtain ⟨z,rfl⟩ := src.onto y
  have htz : t (src.p z) = v₀ (u₀ z) - z := ht z
  change β (α (src.p z)) - src.p z = src.p (t (src.p z))
  calc
    _ = src.p (v₀ (u₀ z)) - src.p z := by rw [hα z,hβ (u₀ z)]
    _ = src.p (v₀ (u₀ z) - z) := (map_sub src.p _ _).symm
    _ = _ := congrArg (fun x : J => src.p x) htz.symm

theorem quotientReverseWithDefects21
    (src : Slice R A J S) (dst : Slice R A J' S')
    (u₀ : J →ₗ[R] J') (v₀ : J' →ₗ[R] J) (α : S →ₗ[R] S')
    (hu : ∀ x, u₀ (src.i x) = dst.i x) (hv : ∀ x, v₀ (dst.i x) = src.i x)
    (hα : ∀ z, α (src.p z) = dst.p (u₀ z)) :
    ∃ (β : S' →ₗ[R] S) (t : S →ₗ[R] J) (t' : S' →ₗ[R] J'),
      (∀ z, β (dst.p z) = src.p (v₀ z)) ∧
      β.comp α - LinearMap.id = src.p.comp t ∧
      α.comp β - LinearMap.id = dst.p.comp t' := by
  have hz (x : A) : (src.p.comp v₀) (dst.i x) = 0 := by
    change src.p (v₀ (dst.i x)) = 0
    rw [hv x]
    exact src.zero x
  obtain ⟨β,hβ⟩ := dst.descend (src.p.comp v₀) hz
  obtain ⟨t,ht⟩ := quotientRoundtrip_factorsThroughMiddle21 src dst u₀ v₀ α β hu hv hα hβ
  obtain ⟨t',ht'⟩ := quotientRoundtrip_factorsThroughMiddle21 dst src v₀ u₀ β α hv hu hβ hα
  exact ⟨β,t,t',hβ,ht,ht'⟩

#print axioms quotientReverseWithDefects21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
