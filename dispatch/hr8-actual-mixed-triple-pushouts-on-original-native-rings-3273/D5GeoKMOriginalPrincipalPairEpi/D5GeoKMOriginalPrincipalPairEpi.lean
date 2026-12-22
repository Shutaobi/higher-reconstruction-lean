import D5GeoKMNamedPrincipalLocalizationPushout

/-! Principal restriction into a ring identified by a literal
localization is epic. The localization carrier is abstract. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
open CategoryTheory CategoryTheory.Limits
universe u v
variable {A X Y : Type u} [CommRing A] [CommRing X] [CommRing Y] [Algebra A X]
variable (d : A) [IsLocalization.Away d X]

theorem principalPairEpi (f : A →+* Y) (e : X ≃+* Y)
    (h : e.toRingHom.comp (algebraMap A X) = f) : Epi (CommRingCat.ofHom f) := by
  constructor
  intro B g k eq
  have hcomp : g.hom.comp e.toRingHom = k.hom.comp e.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro a
    have hread : e (algebraMap A X a) = f a := DFunLike.congr_fun h a
    change g.hom (e (algebraMap A X a)) = k.hom (e (algebraMap A X a))
    rw [hread]
    exact congrArg (fun p : CommRingCat.of A ⟶ B => p.hom a) eq
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact DFunLike.congr_fun hcomp x

theorem pushoutOfEpiFactor {C : Type u} [Category.{v} C] {R A B : C}
    (f : R ⟶ A) (g : R ⟶ B) (k : A ⟶ B) [Epi f] (h : f ≫ k = g) :
    IsPushout f g k (𝟙 B) := by
  have w : f ≫ k = g ≫ 𝟙 B := h.trans (Category.comp_id _).symm
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk w (fun s => s.inr) ?_ ?_ ?_
  · intro s
    apply (cancel_epi f).mp
    rw [← Category.assoc, h, s.condition]
  · intro s
    exact Category.id_comp _
  · intro s m _ hm
    exact (Category.id_comp _).symm.trans hm

#print axioms principalPairEpi
#print axioms pushoutOfEpiFactor
end HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
