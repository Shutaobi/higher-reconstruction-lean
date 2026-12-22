import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTriple

/-! Both literal projections of the original reduced triple satisfy
base change against the two ordinary pair projections. The connecting
map is the original 8659 arrow; its two readbacks are inputs to the
pasted squares, not readbacks of a newly chosen triple. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u

private theorem nativeSameFTripleProjectionSquare
    {T T₀ V V₀ W W₀ A A₀ : Scheme.{u}}
    {f₁ : T ⟶ V} {f₂ : T ⟶ W} {g₁ : T₀ ⟶ V₀} {g₂ : T₀ ⟶ W₀}
    {l₁ : V ⟶ A} {l₂ : W ⟶ A} {k₁ : V₀ ⟶ A₀} {k₂ : W₀ ⟶ A₀}
    {r₁ : V ⟶ V₀} {r₂ : W ⟶ W₀} {r : A ⟶ A₀} {q : T ⟶ T₀}
    (H : IsPullback f₁ f₂ l₁ l₂) (H₀ : IsPullback g₁ g₂ k₁ k₂)
    (H₁ : IsPullback l₁ r₁ r k₁) (H₂ : IsPullback l₂ r₂ r k₂)
    (h₁ : q ≫ g₁ = f₁ ≫ r₁) (h₂ : q ≫ g₂ = f₂ ≫ r₂) :
    IsPullback f₁ q r₁ g₁ := by
  have outer : IsPullback (f₂ ≫ r₂) f₁ k₂ (l₁ ≫ r) := H.flip.paste_horiz H₂.flip
  have outer' : IsPullback (q ≫ g₂) f₁ k₂ (r₁ ≫ k₁) := by
    rw [h₂, ← H₁.w]
    exact outer
  exact (outer'.of_right h₁ H₀.flip).flip

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_projectionSquares :
    let D := nativeSameFOriginalClosedFibreAtlasData f
    IsPullback (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c)
        (nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c)
        (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b)
        (pullback.fst (newPairLeft D a b) (newPairLeft D a c)) ∧
      IsPullback (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c)
        (nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c)
        (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a c)
        (pullback.snd (newPairLeft D a b) (newPairLeft D a c)) := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a c
  let k₁ := newPairLeft D a b
  let k₂ := newPairLeft D a c
  letI : IsOpenImmersion l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b
  letI : IsOpenImmersion l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a c
  have H : IsPullback (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c)
      (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c) l₁ l₂ :=
    IsPullback.of_hasPullback l₁ l₂
  have H₀ : IsPullback (pullback.fst k₁ k₂) (pullback.snd k₁ k₂) k₁ k₂ :=
    IsPullback.of_hasPullback k₁ k₂
  have H₁ := nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a b
  have H₂ := nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a c
  have h₁ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_fst f a b c
  have h₂ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_snd f a b c
  exact ⟨nativeSameFTripleProjectionSquare H H₀ H₁ H₂ h₁ h₂,
    nativeSameFTripleProjectionSquare H.flip H₀.flip H₂ H₁ h₂ h₁⟩

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_projectionSquares
end HigherReconstruction.D5ActualAffine
end
