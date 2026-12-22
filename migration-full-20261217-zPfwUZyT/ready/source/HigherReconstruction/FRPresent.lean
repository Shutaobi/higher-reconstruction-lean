import HigherReconstruction.FQDescend
import HigherReconstruction.FPComplete

/-!
# The ordinary deformed preprojective presentation, without any completeness assumption
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



/-- Ordinary presentation, not the completed one. The test targets range over
    arbitrary algebras, with no restriction on the central parameter ideal. -/
structure Presented (D : Diagram b B) : Prop where
  one : Full D
  property : ∀ {T : Type u} [Ring T] [Algebra R T] (H : Diagram b T), Full H →
    ∃! f : B →ₐ[R] T, (∀ i, f (D.E i) = H.E i) ∧ (∀ a, f (D.X a) = H.X a)

namespace Presented
variable (p : Presented D)

def lift (H : Diagram b S) (h : Full H) : B →ₐ[R] S :=
  Classical.choose ((p.property H h).exists)

theorem lift_e (H : Diagram b S) (h : Full H) (i : V) :
    p.lift H h (D.E i) = H.E i :=
  (Classical.choose_spec ((p.property H h).exists)).1 i

theorem lift_a (H : Diagram b S) (h : Full H) (a : Edge) :
    p.lift H h (D.X a) = H.X a :=
  (Classical.choose_spec ((p.property H h).exists)).2 a

include p in
theorem ext (f g : B →ₐ[R] S) (he : ∀ i, f (D.E i) = g (D.E i))
    (ha : ∀ a, f (D.X a) = g (D.X a)) : f = g :=
  by
    apply (p.property (under D g) (full_under D g p.one)).unique
    · exact ⟨he,ha⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩

def toSeries (I : Ideal R) : B →ₐ[R] A I b :=
  p.lift (diagram I b) (full_diagram _ _)

theorem toSeries_e (I : Ideal R) (i : V) :
    p.toSeries I (D.E i) = vtx I b i :=
  p.lift_e (diagram I b) (full_diagram _ _) i

theorem toSeries_a (I : Ideal R) (a : Edge) :
    p.toSeries I (D.X a) = arr I b a :=
  p.lift_a (diagram I b) (full_diagram _ _) a

end Presented
#print axioms Presented.ext
#print axioms Presented.toSeries
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

