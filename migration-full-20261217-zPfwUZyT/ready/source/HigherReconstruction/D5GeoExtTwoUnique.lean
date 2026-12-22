import HigherReconstruction.D5GeoExtTwoLift

/-! A difference of two double lifts is zero in the Hom cokernel.
The first projective term supplies precisely the extra homotopy step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
variable {R X Y Z P Q : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (l : Slice R Y P X) (r : Slice R Z Q Y)
set_option maxHeartbeats 300000

open Fibre.Through

abbrev Cokernel := HomCoker R r.i

def cl : (Z →ₗ[R] R) →ₗ[R] Cokernel r := (LinearMap.range (restrict R r.i)).mkQ

theorem cl_onto : Function.Surjective (cl r) :=
  (LinearMap.range (restrict R r.i)).mkQ_surjective

theorem cl_zero (x : Z →ₗ[R] R) : cl r x=0 ↔ ∃ y : Q →ₗ[R] R, y.comp r.i=x := by
  unfold cl
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

variable {l r} {a a' : Module.End R X} {b b' : Module.End R Y} {z z' : Module.End R Z}

theorem Lifts.diff (h : Lifts l a b) (h' : Lifts l a b') :
    ∃ t : P →ₗ[R] Y, t.comp l.i=b-b' := by
  obtain ⟨g,hg,hi⟩ := h.minus h'
  obtain ⟨t,ht⟩ := l.factor g (fun x => by
    rw [sub_self,LinearMap.zero_comp] at hg
    exact LinearMap.congr_fun hg x)
  exact ⟨t,LinearMap.ext fun x => l.inj ((ht (l.i x)).trans (LinearMap.congr_fun hi x))⟩

theorem Twice.diff [Module.Projective R P] (h : Twice l r a z) (h' : Twice l r a z') :
    ∃ u : Q →ₗ[R] Z, u.comp r.i=z-z' := by
  obtain ⟨b,j,k⟩ := h
  obtain ⟨b',j',k'⟩ := h'
  obtain ⟨t,ht⟩ := j.diff j'
  obtain ⟨s,hs⟩ := Module.projective_lifting_property r.p t r.onto
  have alt : Lifts r (b-b') 0 := by
    refine ⟨s.comp (l.i.comp r.p),?_,?_⟩
    · rw [←LinearMap.comp_assoc,hs,←LinearMap.comp_assoc,ht]
    · apply LinearMap.ext
      intro y
      rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,r.zero,
        map_zero,map_zero,LinearMap.comp_apply,LinearMap.zero_apply,map_zero]
  obtain ⟨u,hu⟩ := (k.minus k').diff alt
  exact ⟨u,hu.trans (sub_zero _)⟩

theorem Twice.congr [Module.Projective R P] (h : Twice l r a z) (h' : Twice l r a z')
    (x : Z →ₗ[R] R) : cl r (x.comp z)=cl r (x.comp z') := by
  obtain ⟨u,hu⟩ := h.diff h'
  rw [←sub_eq_zero,←map_sub,cl_zero]
  exact ⟨x.comp u,by rw [LinearMap.comp_assoc,hu,LinearMap.comp_sub]⟩


end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
