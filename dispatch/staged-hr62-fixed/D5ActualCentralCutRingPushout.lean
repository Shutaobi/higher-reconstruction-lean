import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The honest affine central base change by t=0 is a chart quotient
by the image of t, not the maximal-ideal field fibre and not a reduced
subscheme. All structure maps have their literal quotient readback. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
universe u
variable {R A : Type u} [CommRing R] [CommRing A]

abbrev ActualCentralCutRing (t : R) := R ⧸ Ideal.span ({t} : Set R)

abbrev actualCentralCutMap (t : R) : R →+* ActualCentralCutRing t :=
  Ideal.Quotient.mk (Ideal.span ({t} : Set R))

@[simp] theorem actualCentralCutMap_time (t : R) : actualCentralCutMap t t = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))

def actualCentralCutScalar (f : R →+* A) (t : R) : ActualCentralCutRing t →+* ActualCentralCutRing (f t) :=
  Ideal.Quotient.lift (Ideal.span ({t} : Set R)) ((actualCentralCutMap (f t)).comp f) (by
    have h : Ideal.span ({t} : Set R) ≤ RingHom.ker ((actualCentralCutMap (f t)).comp f) :=
      Ideal.span_le.mpr (by
        intro x hx
        have e : x = t := Set.mem_singleton_iff.mp hx
        subst x
        exact actualCentralCutMap_time (f t))
    exact fun x hx => h hx)

theorem actualCentralCutScalar_reads (f : R →+* A) (t : R) (x : R) :
    actualCentralCutScalar f t (actualCentralCutMap t x) = actualCentralCutMap (f t) (f x) :=
  rfl

private theorem actualCentralCutSquare (f : R →+* A) (t : R) :
    CommRingCat.ofHom (actualCentralCutMap t) ≫ CommRingCat.ofHom (actualCentralCutScalar f t) =
    CommRingCat.ofHom f ≫ CommRingCat.ofHom (actualCentralCutMap (f t)) := by
  apply CommRingCat.hom_ext
  exact RingHom.ext (actualCentralCutScalar_reads f t)

private def actualCentralCutDesc (f : R →+* A) (t : R)
    (s : PushoutCocone (CommRingCat.ofHom (actualCentralCutMap t)) (CommRingCat.ofHom f)) :
    ActualCentralCutRing (f t) →+* s.pt := by
  refine Ideal.Quotient.lift _ s.inr.hom ?_
  have h : Ideal.span ({f t} : Set A) ≤ RingHom.ker s.inr.hom := by
    apply Ideal.span_le.mpr
    intro x hx
    have e : x = f t := Set.mem_singleton_iff.mp hx
    subst x
    have w := congrArg (fun k : CommRingCat.of R ⟶ s.pt => k.hom t) s.condition
    change s.inl.hom (actualCentralCutMap t t) = s.inr.hom (f t) at w
    rw [actualCentralCutMap_time, map_zero] at w
    exact w.symm
  exact fun x hx => h hx

theorem actualCentralCut_ring_pushout (f : R →+* A) (t : R) :
    IsPushout (CommRingCat.ofHom (actualCentralCutMap t)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (actualCentralCutScalar f t)) (CommRingCat.ofHom (actualCentralCutMap (f t))) := by
  let w := actualCentralCutSquare f t
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s => CommRingCat.ofHom (actualCentralCutDesc f t s))
    ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change s.inr.hom (f r) = s.inl.hom (actualCentralCutMap t r)
    exact (congrArg (fun k : CommRingCat.of R ⟶ s.pt => k.hom r) s.condition).symm
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  · intro s m _ hr
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun k : CommRingCat.of A ⟶ s.pt => k.hom a) hr

#print axioms actualCentralCutScalar_reads
#print axioms actualCentralCut_ring_pushout
end HigherReconstruction.D5ActualAffine
end
