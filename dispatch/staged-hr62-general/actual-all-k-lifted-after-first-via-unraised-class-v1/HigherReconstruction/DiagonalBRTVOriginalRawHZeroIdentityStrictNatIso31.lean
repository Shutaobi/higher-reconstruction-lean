import HigherReconstruction.DiagonalBRTVOriginalTableHZeroStrictReadFacade31

/-! Descent of an ordinary natural isomorphism from closed strict
representatives, using the original unraised H⁰ on the same labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w a b c
variable {k : Type u} [Field k] {O : Type w} {D : Type a}
variable [CategoryTheory.Category.{b} O] [CategoryTheory.Category.{c} D]

def originalHZeroNatIso_of_strictIdentityRead31 (T : Table.{u,v,w} k O)
    (r : ∀ {A B : O}, (A ⟶ B) → T.ZMap A B 0)
    (r_id : ∀ A, r (𝟙 A) = ⟨T.id A, T.closed A⟩)
    (r_comp : ∀ {A B C : O} (f : A ⟶ B) (g : B ⟶ C),
      r (f ≫ g) = T.zcomp (zero_add (0:ℤ)) (r g) (r f))
    (r_surj : ∀ A B, Function.Surjective (fun f : A ⟶ B => degreeZero (r f)))
    (G K : OriginalHZeroObj31 T ⥤ D)
    (e : T.originalFunctor_of_strictClosedZero31 (fun A : O => A) r r_id r_comp ⋙ G ≅
      T.originalFunctor_of_strictClosedZero31 (fun A : O => A) r r_id r_comp ⋙ K) :
    G ≅ K := by
  let S := T.originalFunctor_of_strictClosedZero31 (fun A : O => A) r r_id r_comp
  have e₀ : S ⋙ G ≅ S ⋙ K := e
  refine NatIso.ofComponents (fun X => ?_) ?_
  · rcases X with ⟨X⟩
    exact e₀.app X
  · rintro ⟨A⟩ ⟨B⟩ z
    obtain ⟨f, hf⟩ := r_surj A B z
    have hm : S.map f = z := hf
    have h := e₀.hom.naturality f
    change G.map (S.map f) ≫ (e₀.app B).hom = (e₀.app A).hom ≫ K.map (S.map f) at h
    rw [hm] at h
    exact h

#print axioms originalHZeroNatIso_of_strictIdentityRead31

end HigherReconstruction.PointRecovery.Morita.Table
