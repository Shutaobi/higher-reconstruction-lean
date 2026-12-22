import D5GeoKMNamedPrincipalLocalizationPushout

/-! Ring-theoretic pushout for a union of two marked principal opens.
The condition only asserts the needed universal unit implication in
a target ring, with no replacement of the actual denominator types. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
open CategoryTheory CategoryTheory.Limits
universe u
variable {A X Y Z : Type u} [CommRing A] [CommRing X] [CommRing Y] [CommRing Z]
variable [Algebra A X] [Algebra A Y] [Algebra A Z] (x y z : A)
variable [IsLocalization.Away x X] [IsLocalization.Away y Y] [IsLocalization.Away z Z]
local notation "ιX" => (CommRingCat.ofHom (algebraMap A X))
local notation "ιY" => (CommRingCat.ofHom (algebraMap A Y))

private def unionPushoutRead (s : PushoutCocone ιX ιY) : A →+* s.pt :=
  s.inl.hom.comp (algebraMap A X)

private theorem unionPushoutRead_right (s : PushoutCocone ιX ιY) (a : A) :
    unionPushoutRead s a = s.inr.hom (algebraMap A Y a) :=
  congrArg (fun f : CommRingCat.of A ⟶ s.pt => f.hom a) s.condition

variable (l : X →+* Z) (r : Y →+* Z)
variable (H : ∀ (T : Type u) [CommRing T] (f : A →+* T), IsUnit (f x) → IsUnit (f y) → IsUnit (f z))

private theorem unionPushout_square
    (hl : l.comp (algebraMap A X) = algebraMap A Z)
    (hr : r.comp (algebraMap A Y) = algebraMap A Z) :
    ιX ≫ CommRingCat.ofHom l = ιY ≫ CommRingCat.ofHom r :=
  CommRingCat.hom_ext (hl.trans hr.symm)

private def unionPushoutLift (s : PushoutCocone ιX ιY) : Z →+* s.pt :=
  IsLocalization.Away.lift (S := Z) (g := unionPushoutRead s) z
    (H s.pt (unionPushoutRead s)
      ((IsLocalization.Away.algebraMap_isUnit (S := X) x).map s.inl.hom)
      (by
        rw [unionPushoutRead_right]
        exact (IsLocalization.Away.algebraMap_isUnit (S := Y) y).map s.inr.hom))

private theorem unionPushoutLift_read (s : PushoutCocone ιX ιY) (a : A) :
    unionPushoutLift x y z H s (algebraMap A Z a) = unionPushoutRead s a :=
  IsLocalization.Away.lift_eq _ _ _

theorem principalUnion_isPushout
    (hl : l.comp (algebraMap A X) = algebraMap A Z)
    (hr : r.comp (algebraMap A Y) = algebraMap A Z)
    (H : ∀ (T : Type u) [CommRing T] (f : A →+* T), IsUnit (f x) → IsUnit (f y) → IsUnit (f z)) :
    IsPushout ιX ιY (CommRingCat.ofHom l) (CommRingCat.ofHom r) := by
  refine ⟨⟨unionPushout_square l r hl hr⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk (unionPushout_square l r hl hr)
    (fun s => CommRingCat.ofHom (unionPushoutLift x y z H s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro a
    have ha : l (algebraMap A X a) = algebraMap A Z a := DFunLike.congr_fun hl a
    change unionPushoutLift x y z H s (l (algebraMap A X a)) = unionPushoutRead s a
    rw [ha, unionPushoutLift_read]
  · intro s
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers y)
    apply RingHom.ext
    intro a
    have ha : r (algebraMap A Y a) = algebraMap A Z a := DFunLike.congr_fun hr a
    change unionPushoutLift x y z H s (r (algebraMap A Y a)) = s.inr.hom (algebraMap A Y a)
    rw [ha, unionPushoutLift_read, unionPushoutRead_right]
  · intro s a h _
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers z)
    apply RingHom.ext
    intro b
    have hb : a.hom (l (algebraMap A X b)) = unionPushoutRead s b :=
      congrArg (fun q : CommRingCat.of X ⟶ s.pt => q.hom (algebraMap A X b)) h
    have hread : l (algebraMap A X b) = algebraMap A Z b := DFunLike.congr_fun hl b
    change a.hom (algebraMap A Z b) = unionPushoutLift x y z H s (algebraMap A Z b)
    calc
      _ = a.hom (l (algebraMap A X b)) := congrArg a.hom hread.symm
      _ = unionPushoutRead s b := hb
      _ = _ := (unionPushoutLift_read x y z H s b).symm

#print axioms principalUnion_isPushout
end HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
