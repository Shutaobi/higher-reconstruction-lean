import HROriginalKMBaseChangeOpenDescent

/-! Identity-valued local pullbacks glue over the actual target of
the cut. A cover is used only where it genuinely covers that target.
Neither arbitrary scheme equality from equality of points nor a
separatedness premise is used. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffOpenIdentityGlue
universe u v
variable {T X B : Scheme.{u}}

theorem identityPullback_precomp {s : T ⟶ X} {f : X ⟶ B} {q : T ⟶ B}
    (h : IsPullback s (𝟙 T) f q) {S : Scheme.{u}} (k : S ⟶ T) :
    IsPullback (k ≫ s) (𝟙 S) f (k ≫ q) := by
  have hw : (k ≫ s) ≫ f = (𝟙 S) ≫ (k ≫ q) := by
    rw [Category.assoc, h.w, Category.id_comp, Category.id_comp]
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk hw (fun D => D.snd) ?_ ?_ ?_
  · intro D
    have hd : D.fst ≫ f = (D.snd ≫ k) ≫ q := by simpa only [Category.assoc] using D.condition
    let a := h.lift D.fst (D.snd ≫ k) hd
    have h₁ : a ≫ s = D.fst := h.lift_fst _ _ _
    have h₂ : a = D.snd ≫ k := by simpa only [Category.comp_id] using h.lift_snd D.fst (D.snd ≫ k) hd
    rw [← Category.assoc, ← h₂, h₁]
  · intro D
    exact Category.comp_id _
  · intro D m _ hm
    exact (Category.comp_id m).symm.trans hm

variable (C : Scheme.OpenCover.{v} T) (f : X ⟶ B) (q : T ⟶ B)
variable (m : ∀ a, C.X a ⟶ X)
variable (hm : ∀ a, IsPullback (m a) (𝟙 _) f (C.f a ≫ q))

include hm

private theorem localIdentityGlue_overlap (a b : C.I₀) :
    pullback.fst (C.f a) (C.f b) ≫ m a = pullback.snd (C.f a) (C.f b) ≫ m b := by
  let l := pullback.fst (C.f a) (C.f b)
  let r := pullback.snd (C.f a) (C.f b)
  have hab : l ≫ C.f a = r ≫ C.f b := pullback.condition
  have hw : (r ≫ m b) ≫ f = l ≫ (C.f a ≫ q) := by
    rw [Category.assoc, (hm b).w, Category.id_comp, ← Category.assoc, ← hab, Category.assoc]
  let t := (hm a).lift (r ≫ m b) l hw
  have ht : t = l := by
    simpa only [Category.comp_id] using (hm a).lift_snd (r ≫ m b) l hw
  change l ≫ m a = r ≫ m b
  rw [← ht]
  exact (hm a).lift_fst _ _ _

def glueLocalIdentity : T ⟶ X :=
  C.glueMorphisms m (localIdentityGlue_overlap C f q m hm)

theorem glueLocalIdentity_reads (a : C.I₀) :
    C.f a ≫ glueLocalIdentity C f q m hm = m a :=
  C.ι_glueMorphisms _ _ _

theorem glueLocalIdentity_over :
    glueLocalIdentity C f q m hm ≫ f = q := by
  apply C.hom_ext
  intro a
  rw [← Category.assoc, glueLocalIdentity_reads, (hm a).w, Category.id_comp]

theorem glueLocalIdentity_isPullback :
    IsPullback (glueLocalIdentity C f q m hm) (𝟙 T) f q := by
  let P : HROriginalKMBaseChangeOpenDescent.Data C q f (𝟙 T) (glueLocalIdentity C f q m hm) :=
    { square := by rw [Category.id_comp, glueLocalIdentity_over]
      chart := C.X
      inc := C.f
      toOld := fun _ => 𝟙 _
      restricted := fun a =>
        (IsPullback.of_horiz_isIso ⟨(Category.id_comp (C.f a)).trans (Category.comp_id (C.f a)).symm⟩).flip
      localPB := by
        intro a
        rw [glueLocalIdentity_reads]
        exact (hm a).flip }
  exact (HROriginalKMBaseChangeOpenDescent.global_isPullback P).flip

#print axioms identityPullback_precomp
#print axioms glueLocalIdentity_reads
#print axioms glueLocalIdentity_over
#print axioms glueLocalIdentity_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffOpenIdentityGlue
