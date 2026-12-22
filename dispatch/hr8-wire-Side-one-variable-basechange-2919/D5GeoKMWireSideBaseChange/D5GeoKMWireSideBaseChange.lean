import D5GeoKMOverlap
import Mathlib.Algebra.Category.Ring.Constructions

/-! Universal property of the preexisting two-equation polynomial
chart, over arbitrary commutative rings. Changing the actual four
coefficients commutes with this quotient presentation, by the
pushout property and without any flatness or schematic image claim. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.WireSideBaseChange
open Polynomial (C X)
open CategoryTheory CategoryTheory.Limits
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

def sideBase (d : Side R) : R →+* Chart d :=
  (Ideal.Quotient.mk (relations d)).comp C

theorem chart_side_relA (d : Side R) :
    sideBase d d.a - coord d * sideBase d d.b = 0 := by
  have h : C d.a - X * C d.b ∈ relations d := Ideal.subset_span (by simp)
  simpa only [sideBase, coord, RingHom.comp_apply, map_sub, map_mul] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr h)

theorem chart_side_relD (d : Side R) :
    coord d * sideBase d d.c + sideBase d d.e = 0 := by
  have h : X * C d.c + C d.e ∈ relations d := Ideal.subset_span (by simp)
  simpa only [sideBase, coord, RingHom.comp_apply, map_add, map_mul] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr h)

variable (d : Side R) (f : R →+* S) (z : S)

def sideEvaluation : Polynomial R →+* S := Polynomial.eval₂RingHom f z

private theorem sideEvaluation_C (a : R) : sideEvaluation f z (C a) = f a := by
  simp only [sideEvaluation, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
private theorem sideEvaluation_X : sideEvaluation f z X = z := by
  simp only [sideEvaluation, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

def sideLift (hA : f d.a - z * f d.b = 0) (hD : z * f d.c + f d.e = 0) : Chart d →+* S :=
  Ideal.Quotient.lift (relations d) (sideEvaluation f z) (by
    have h : relations d ≤ RingHom.ker (sideEvaluation f z) := by
      refine Ideal.span_le.mpr ?_
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · apply RingHom.mem_ker.mpr
        simpa only [map_sub, map_mul, sideEvaluation_C, sideEvaluation_X] using hA
      · apply RingHom.mem_ker.mpr
        simpa only [map_add, map_mul, sideEvaluation_C, sideEvaluation_X] using hD
    exact fun _ ht => RingHom.mem_ker.mp (h ht))

variable (hA : f d.a - z * f d.b = 0) (hD : z * f d.c + f d.e = 0)

theorem sideLift_C (a : R) : sideLift d f z hA hD (sideBase d a) = f a := by
  rw [sideBase, RingHom.comp_apply, sideLift, Ideal.Quotient.lift_mk, sideEvaluation_C]
theorem sideLift_X : sideLift d f z hA hD (coord d) = z := by
  rw [coord, sideLift, Ideal.Quotient.lift_mk, sideEvaluation_X]

theorem side_hom_ext (l r : Chart d →+* S)
    (h_C : ∀ a : R, l (sideBase d a) = r (sideBase d a))
    (h_X : l (coord d) = r (coord d)) : l = r := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact h_C a
  · exact h_X

def mapSide : Side S := ⟨f d.a, f d.b, f d.c, f d.e⟩

def sideChange : Chart d →+* Chart (mapSide d f) :=
  sideLift d ((sideBase (mapSide d f)).comp f) (coord (mapSide d f))
    (chart_side_relA (mapSide d f)) (chart_side_relD (mapSide d f))

theorem sideChange_C (a : R) : sideChange d f (sideBase d a) = sideBase (mapSide d f) (f a) :=
  sideLift_C d _ _ _ _ a
theorem sideChange_X : sideChange d f (coord d) = coord (mapSide d f) :=
  sideLift_X d _ _ _ _

theorem sideChange_square :
    CommRingCat.ofHom (sideBase d) ≫ CommRingCat.ofHom (sideChange d f) =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (sideBase (mapSide d f)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact sideChange_C d f a

private theorem sideCocone_reads
    (s : PushoutCocone (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)) (a : R) :
    s.inl.hom (sideBase d a) = s.inr.hom (f a) :=
  congrArg (fun h : CommRingCat.of R ⟶ s.pt => h.hom a) s.condition

private theorem sideCocone_relA
    (s : PushoutCocone (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)) :
    s.inr.hom (mapSide d f).a - s.inl.hom (coord d) * s.inr.hom (mapSide d f).b = 0 := by
  change s.inr.hom (f d.a) - s.inl.hom (coord d) * s.inr.hom (f d.b) = 0
  rw [← sideCocone_reads d f s d.a, ← sideCocone_reads d f s d.b, ← map_mul, ← map_sub,
    chart_side_relA, map_zero]

private theorem sideCocone_relD
    (s : PushoutCocone (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)) :
    s.inl.hom (coord d) * s.inr.hom (mapSide d f).c + s.inr.hom (mapSide d f).e = 0 := by
  change s.inl.hom (coord d) * s.inr.hom (f d.c) + s.inr.hom (f d.e) = 0
  rw [← sideCocone_reads d f s d.c, ← sideCocone_reads d f s d.e, ← map_mul, ← map_add,
    chart_side_relD, map_zero]

private def sideCocone_lift
    (s : PushoutCocone (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)) :
    Chart (mapSide d f) →+* s.pt :=
  sideLift (mapSide d f) s.inr.hom (s.inl.hom (coord d)) (sideCocone_relA d f s) (sideCocone_relD d f s)

private theorem sideCocone_lift_C
    (s : PushoutCocone (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)) (a : S) :
    sideCocone_lift d f s (sideBase (mapSide d f) a) = s.inr.hom a :=
  sideLift_C (mapSide d f) _ _ _ _ a

private theorem sideCocone_lift_X
    (s : PushoutCocone (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)) :
    sideCocone_lift d f s (coord (mapSide d f)) = s.inl.hom (coord d) :=
  sideLift_X (mapSide d f) _ _ _ _

theorem sideChange_isPushout :
    IsPushout (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (sideChange d f)) (CommRingCat.ofHom (sideBase (mapSide d f))) := by
  refine ⟨⟨sideChange_square d f⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk (sideChange_square d f)
    (fun s => CommRingCat.ofHom (sideCocone_lift d f s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply side_hom_ext d
    · intro a
      change sideCocone_lift d f s (sideChange d f (sideBase d a)) = s.inl.hom (sideBase d a)
      rw [sideChange_C, sideCocone_lift_C, sideCocone_reads]
    · change sideCocone_lift d f s (sideChange d f (coord d)) = s.inl.hom (coord d)
      rw [sideChange_X, sideCocone_lift_X]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact sideCocone_lift_C d f s a
  · intro s m hl hr
    apply CommRingCat.hom_ext
    apply side_hom_ext (mapSide d f)
    · intro a
      have ha : m.hom (sideBase (mapSide d f) a) = s.inr.hom a :=
        congrArg (fun h : CommRingCat.of S ⟶ s.pt => h.hom a) hr
      exact ha.trans (sideCocone_lift_C d f s a).symm
    · have hz : m.hom (sideChange d f (coord d)) = s.inl.hom (coord d) :=
        congrArg (fun h : CommRingCat.of (Chart d) ⟶ s.pt => h.hom (coord d)) hl
      rw [sideChange_X] at hz
      exact hz.trans (sideCocone_lift_X d f s).symm

#print axioms sideLift_C
#print axioms sideLift_X
#print axioms side_hom_ext
#print axioms sideChange_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.WireSideBaseChange
