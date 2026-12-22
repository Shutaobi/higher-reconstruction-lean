import HROriginalKMNativeSpecPushout

/-! Compare two actual Cartesian pullbacks over two isomorphic
base tests, and retain the same left projection and the precise
chosen right test map under their comparison. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.HROriginalKMPullbackIsoChangeTest
universe u v
variable {C : Type u} [Category.{v} C]

structure Compatibility {A B X S T : C}
    (pA : A ⟶ X) (sA : A ⟶ S) (pB : B ⟶ X) (sB : B ⟶ T) (e : S ≅ T) where
  iso : A ≅ B
  hom_left : iso.hom ≫ pB = pA
  hom_right : iso.hom ≫ sB = sA ≫ e.hom
  inv_left : iso.inv ≫ pA = pB
  inv_right : iso.inv ≫ sA = sB ≫ e.inv

def comparePullbacks {A B X Y S T : C}
    {pA : A ⟶ X} {sA : A ⟶ S} {pB : B ⟶ X} {sB : B ⟶ T}
    {f : X ⟶ Y} {i : S ⟶ Y} {j : T ⟶ Y}
    (P : IsPullback pA sA f i) (Q : IsPullback pB sB f j) (e : S ≅ T)
    (h : e.hom ≫ j = i) : Compatibility pA sA pB sB e := by
  have h' : e.inv ≫ i = j := by rw [← h,Iso.inv_hom_id_assoc]
  have hf : pA ≫ f = (sA ≫ e.hom) ≫ j := by rw [Category.assoc,h]; exact P.w
  have hg : pB ≫ f = (sB ≫ e.inv) ≫ i := by rw [Category.assoc,h']; exact Q.w
  let F := Q.lift pA (sA ≫ e.hom) hf
  let G := P.lift pB (sB ≫ e.inv) hg
  have f₀ : F ≫ pB = pA := Q.lift_fst _ _ hf
  have f₁ : F ≫ sB = sA ≫ e.hom := Q.lift_snd _ _ hf
  have g₀ : G ≫ pA = pB := P.lift_fst _ _ hg
  have g₁ : G ≫ sA = sB ≫ e.inv := P.lift_snd _ _ hg
  refine ⟨⟨F,G,?_,?_⟩,f₀,f₁,g₀,g₁⟩
  · apply P.hom_ext
    · rw [Category.assoc,g₀,f₀,Category.id_comp]
    · rw [Category.assoc,g₁,←Category.assoc F,f₁,Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  · apply Q.hom_ext
    · rw [Category.assoc,f₀,g₀,Category.id_comp]
    · rw [Category.assoc,f₁,←Category.assoc G,g₁,Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.id_comp]

#print axioms comparePullbacks
end HigherReconstruction.HROriginalKMPullbackIsoChangeTest
