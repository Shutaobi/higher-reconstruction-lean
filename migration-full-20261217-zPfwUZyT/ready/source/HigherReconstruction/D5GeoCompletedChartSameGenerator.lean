import HigherReconstruction.D5GeoCompletedChartOwnColumn

/-! All four comparison fields and both bijectivities simultaneously.
Keep the maps on every coefficient inside the statement, with the
same scalar and non-free summands, before specializing the base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
open FiniteQuotient.Standard
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {R Γ A : Type u} [CommRing R] [Ring Γ] [Ring A] [Algebra R Γ] [Algebra R A]
  (f : Γ →ₐ[R] A) (p : Γ) (scalar : Scalar R (f p))

def SameGenerator : Prop :=
    ∃ (h : Scalar R p) (π : (R × ↥(rest R p)) ≃ₗ[R] R × ↥(rest R (f p))),
      (∀ r, π (r,0) = (r,0)) ∧
      (∀ x, (π x).2.val = f x.2.val) ∧
      (∀ x, put R (f p) (π x) = f (put R p x)) ∧
      h.push p = (C R ↥(rest R p)).e ∧ scalar.push (f p) = (C R ↥(rest R (f p))).e ∧
      Function.Bijective h.push ∧ Function.Bijective (scalar.push.comp f) ∧
      ∀ x, π.conj (h.push x) = scalar.push (f x)

theorem same_generator (hf : Function.Bijective f)
    (bij : Function.Bijective (scalar.push.comp f)) : SameGenerator f p scalar := by
  let h := original_scalar f p hf scalar
  refine ⟨h,restrictGenerator f p hf,on_free f p hf,?_,on_put f p hf,
    h.push_free,scalar.push_free,original_bijective f p hf scalar bij,bij,
    conjugated f p hf scalar⟩
  intro x
  rfl

theorem from_augmentation (hf : Function.Injective f)
    (b : Scalar R (f.rangeRestrict p))
    (bij : Function.Bijective (b.push.comp f.rangeRestrict)) :
    SameGenerator f.rangeRestrict p b :=
  same_generator f.rangeRestrict p b
    ⟨fun _ _ e => hf (congrArg Subtype.val e),f.rangeRestrict_surjective⟩ bij

#print axioms SameGenerator
#print axioms same_generator
#print axioms from_augmentation
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
