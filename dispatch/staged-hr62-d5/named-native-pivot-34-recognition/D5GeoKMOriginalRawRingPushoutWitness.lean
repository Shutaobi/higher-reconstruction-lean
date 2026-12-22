import D5GeoKMNamedPrincipalLocalizationPushout

/-! A raw, explicitly typed commutative-ring pushout witness and
its single conversion to a categorical pushout. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRawRingPushout
open CategoryTheory CategoryTheory.Limits
universe u
variable {R A B N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing N]

structure OriginalRawPushoutWitness (f : R →+* A) (g : R →+* B) (p : A →+* N) (m : B →+* N) where
  square : p.comp f = m.comp g
  desc : ∀ (T : Type u) [CommRing T] (a : A →+* T) (b : B →+* T), a.comp f = b.comp g → N →+* T
  desc_left : ∀ (T : Type u) [CommRing T] (a : A →+* T) (b : B →+* T) (h : a.comp f = b.comp g),
    (desc T a b h).comp p = a
  desc_right : ∀ (T : Type u) [CommRing T] (a : A →+* T) (b : B →+* T) (h : a.comp f = b.comp g),
    (desc T a b h).comp m = b
  desc_unique : ∀ (T : Type u) [CommRing T] (a : A →+* T) (b : B →+* T) (h : a.comp f = b.comp g)
    (k : N →+* T), k.comp p = a → k.comp m = b → k = desc T a b h

variable {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}

private theorem originalRawPushoutCocone_condition
    (s : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom g)) :
    s.inl.hom.comp f = s.inr.hom.comp g :=
  congrArg (fun h : CommRingCat.of R ⟶ s.pt => h.hom) s.condition

theorem OriginalRawPushoutWitness.isPushout (D : OriginalRawPushoutWitness f g p m) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom p) (CommRingCat.ofHom m) := by
  have w : CommRingCat.ofHom f ≫ CommRingCat.ofHom p = CommRingCat.ofHom g ≫ CommRingCat.ofHom m :=
    CommRingCat.hom_ext D.square
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (D.desc s.pt s.inl.hom s.inr.hom (originalRawPushoutCocone_condition s))) ?_ ?_ ?_
  · intro s
    exact CommRingCat.hom_ext (D.desc_left s.pt s.inl.hom s.inr.hom (originalRawPushoutCocone_condition s))
  · intro s
    exact CommRingCat.hom_ext (D.desc_right s.pt s.inl.hom s.inr.hom (originalRawPushoutCocone_condition s))
  · intro s k h₁ h₂
    exact CommRingCat.hom_ext (D.desc_unique s.pt s.inl.hom s.inr.hom (originalRawPushoutCocone_condition s) k.hom
      (congrArg (fun q : CommRingCat.of A ⟶ s.pt => q.hom) h₁) (congrArg (fun q : CommRingCat.of B ⟶ s.pt => q.hom) h₂))

#print axioms OriginalRawPushoutWitness.isPushout
end HigherReconstruction.D5Contact.HROriginalRawRingPushout
