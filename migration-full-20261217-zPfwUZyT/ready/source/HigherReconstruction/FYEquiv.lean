import HigherReconstruction.FRJets
import HigherReconstruction.FSLimit

/-!
# When the ordinary presentation is complete, the marked completion map is an isomorphism
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



namespace Presented
variable (p : Presented D) (hb : ∀ i, b i ∈ I)

include hb in
theorem bijective [IsAdicComplete I B] : Function.Bijective (p.toSeries I) := by
  let f := (p.toSeries I).toRingHom
  let g := RingHom.id B
  have c : Control I f I g 1 := by
    refine ⟨by decide,fun n x h => ?_⟩
    rw [one_mul] at h
    exact (p.reflects hb _ _).mp h
  have d : Control I g I f 1 := by
    refine ⟨by decide,fun n x h => ?_⟩
    rw [one_mul] at h
    exact (p.reflects hb _ _).mpr h
  constructor
  · intro x y h
    have a := Close.graph I f I g x
    change f x = f y at h
    rw [h] at a
    exact Close.single c a (Close.graph I f I g y)
  · letI := separated I b
    have dense' : DenseImage I f := p.dense hb
    intro z
    obtain ⟨y,h⟩ := Close.exists_limit dense' c z
    exact ⟨y,Close.single d (Close.graph I g I f y) h.flip⟩

def equiv [IsAdicComplete I B] : B ≃ₐ[R] A I b :=
  AlgEquiv.ofBijective (p.toSeries I) (p.bijective hb)

end Presented
#print axioms Presented.equiv
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

