import HigherReconstruction.FRJets

/-!
# Jetwise isomorphism is induced by the canonical vertex-and-arrow map
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



namespace Presented
variable (p : Presented D) (hb : ∀ i, b i ∈ I) (n : ℕ)

include hb

theorem jet_bijective : Function.Bijective (onMod (I^n) (p.toSeries I)) := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := reduce_onto _ x
    obtain ⟨b,rfl⟩ := reduce_onto _ y
    rw [onMod_reduce,onMod_reduce,reduce_equal,reduce_equal,←map_sub,p.reflects hb]
    exact id
  · intro y
    obtain ⟨a,rfl⟩ := reduce_onto _ y
    exact ⟨p.fromSeries hb n a,p.to_from hb n a⟩

def jets : Mod (I^n) B ≃ₐ[R] Mod (I^n) (A I b) :=
  AlgEquiv.ofBijective _ (p.jet_bijective hb n)

theorem jets_reduce (x : B) :
    p.jets hb n (reduce (I^n) B x) = reduce (I^n) _ (p.toSeries I x) := rfl

end Presented
#print axioms Presented.jets
#print axioms Presented.jets_reduce
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

