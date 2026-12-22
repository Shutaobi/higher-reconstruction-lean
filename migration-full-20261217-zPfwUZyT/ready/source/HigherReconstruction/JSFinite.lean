import HigherReconstruction.D5GeoExtTwoFree

/-!
Finite range lifts along an *arbitrary*, possibly very large, projective presentation.
The induced map on its syzygy need not be the identity, even if the given map is.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Odd.ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
variable {R X Y P : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup P] [Module R P] (l : Slice R Y P X) [Module.Projective R P]
set_option maxHeartbeats 400000

/-- Factor the middle map through a finite free module, then restrict it to the kernel.
No finite presentation is imposed on the middle term. -/
theorem finite_lift (a : Module.End R X) (ha : Module.Finite R (LinearMap.range a)) :
    ∃ b : Module.End R Y, Lifts l a b ∧ Module.Finite R (LinearMap.range b) := by
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' R (LinearMap.range a)
  obtain ⟨j,hj⟩ := Module.projective_lifting_property q (a.rangeRestrict.comp l.p) hq
  obtain ⟨w,hw⟩ := Module.projective_lifting_property l.p
    ((LinearMap.range a).subtype.comp q) l.onto
  have comm : l.p.comp (w.comp j) = a.comp l.p := by
    rw [←LinearMap.comp_assoc, hw, LinearMap.comp_assoc, hj]
    rfl
  obtain ⟨b,hb⟩ := l.factor ((w.comp j).comp l.i) (fun y => by
    rw [LinearMap.comp_apply,show l.p ((w.comp j) (l.i y)) = a (l.p (l.i y)) from
      LinearMap.congr_fun comm _,l.zero,map_zero])
  refine ⟨b,⟨_,comm,LinearMap.ext fun y => (hb y).symm⟩,?_⟩
  haveI := Module.Finite.of_surjective w.rangeRestrict w.surjective_rangeRestrict
  let f : LinearMap.range b →ₗ[R] LinearMap.range w :=
    (l.i.comp (LinearMap.range b).subtype).codRestrict (LinearMap.range w) (by
      rintro ⟨_,y,rfl⟩
      exact ⟨j (l.i y),(hb y).symm⟩)
  exact Module.Finite.of_injective f (fun _ _ h =>
    Subtype.ext (l.inj (congrArg Subtype.val h)))

#print axioms finite_lift
end HigherReconstruction.D5Contact.Formal.Geometry.Odd.ExtTwo
