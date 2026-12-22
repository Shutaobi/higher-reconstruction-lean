import HigherReconstruction.HR67SameFGenericFromOpenIso

/-! The particular fraction point built from the same original dense-open
isomorphism is topologically generic on that original scheme. This
detects nonempty opens; without a condition on the affine rings, it
does not yet give injectivity on the structure sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R]
variable {U : X.Opens} {W : (Spec R).Opens}
variable (e : (U : Scheme) ≅ (W : Scheme)) (hW : Dense W.1) (hU : Dense U.1)

include hU in
theorem nativeSameFGenericFromDenseOpenIso_range_in_open (B : X.Opens) (hB : Set.Nonempty B.1) :
    Set.range (nativeSameFGenericFromDenseOpenIso e hW).base ⊆ B.1 := by
  obtain ⟨x, hx⟩ := hB
  have hmeet : Set.Nonempty (B.1 ∩ U.1) := by
    by_contra h
    have hs : U.1 ⊆ B.1ᶜ := by
      intro y hy hyB
      exact h ⟨y, hyB, hy⟩
    have hcl : closure U.1 ⊆ B.1ᶜ := closure_minimal hs B.isOpen.isClosed_compl
    exact (hcl (hU x)) hx
  obtain ⟨y, hyB, hyU⟩ := hmeet
  have hy : y ∈ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hyU
  obtain ⟨u, hu⟩ := hy
  obtain ⟨w, hw⟩ := e.inv.homeomorph.surjective u
  let j : (W : Scheme) ⟶ X := e.inv ≫ U.ι
  have hw' : e.inv.base w = u := hw
  have hwB : j.base w ∈ B.1 := by
    change (e.inv ≫ U.ι).base w ∈ B.1
    rw [Scheme.comp_base_apply, hw', hu]
    exact hyB
  let D : (Spec R).Opens :=
    ⟨W.ι.base '' (j.base ⁻¹' B.1),
      W.ι.isOpenEmbedding.isOpenMap _ (B.isOpen.preimage j.base.hom.continuous)⟩
  have hD : Set.Nonempty D.1 := ⟨W.ι.base w, w, hwB, rfl⟩
  let l := nativeSameFFractionLiftToOpen W (nativeSameFBirationalTargetOpen_nonempty W hW)
  rintro _ ⟨p, rfl⟩
  have hp : (Spec.map (nativeSameFFractionMap R)).base p ∈ D.1 :=
    nativeSameFFractionRange_in_open D hD ⟨p, rfl⟩
  have hl : W.ι.base (l.base p) = (Spec.map (nativeSameFFractionMap R)).base p := by
    rw [← Scheme.comp_base_apply]
    exact congrArg (fun a : Spec (NativeSameFFractionRing R) ⟶ Spec R => a.base p)
      (nativeSameFFractionLiftToOpen_over W (nativeSameFBirationalTargetOpen_nonempty W hW))
  have hp' : W.ι.base (l.base p) ∈ W.ι.base '' (j.base ⁻¹' B.1) := by
    change W.ι.base (l.base p) ∈ D.1
    rw [hl]
    exact hp
  obtain ⟨v, hv, heq⟩ := hp'
  have hv' : v = l.base p := W.ι.isOpenEmbedding.injective heq
  change (l ≫ j).base p ∈ B.1
  rw [Scheme.comp_base_apply, ← hv']
  exact hv

include hU in
theorem nativeSameFGenericFromDenseOpenIso_denseRange :
    DenseRange (nativeSameFGenericFromDenseOpenIso e hW).base := by
  intro x
  by_contra hx
  let η := nativeSameFGenericFromDenseOpenIso e hW
  let B : X.Opens := ⟨(closure (Set.range η.base))ᶜ, isClosed_closure.isOpen_compl⟩
  have hB : Set.Nonempty B.1 := ⟨x, hx⟩
  let p : Spec (NativeSameFFractionRing R) := ⟨⊥, Ideal.bot_prime⟩
  have hp : η.base p ∈ Set.range η.base := ⟨p, rfl⟩
  exact (nativeSameFGenericFromDenseOpenIso_range_in_open e hW hU B hB hp) (subset_closure hp)

#print axioms nativeSameFGenericFromDenseOpenIso_range_in_open
#print axioms nativeSameFGenericFromDenseOpenIso_denseRange
end HigherReconstruction.D5ActualAffine
end
