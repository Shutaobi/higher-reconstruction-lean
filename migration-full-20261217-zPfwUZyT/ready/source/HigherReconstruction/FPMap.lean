import HigherReconstruction.FONil

/-!
# Changing coefficients and targets of moment diagrams
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



universe u' v'
variable {R' : Type u'} [CommRing R'] {T : Type v'} [Ring T] [Algebra R' T]

def changeDiagram (D : Diagram b S) {b' : Weyl.Vec R'}
    (f : R →+* R') (g : S →+* T) (hc : ∀ r, g (algebraMap R S r) = algebraMap R' T (f r))
    (hb : ∀ i, f (b i) = b' i) : Diagram b' T where
  E := fun i => g (D.E i)
  X := fun a => g (D.X a)
  ortho i j := by rw [←map_mul,D.ortho];split <;> simp
  source a := by rw [←map_mul,D.source]
  target a := by rw [←map_mul,D.target]
  first := by rw [←map_mul,D.first,Algebra.smul_def,map_mul,hc,map_sub,hb,hb,Algebra.smul_def]
  second := by
    rw [←map_mul,←map_mul,←map_sub,D.second,Algebra.smul_def,map_mul,hc,map_sub,hb,hb,
      Algebra.smul_def]
  fork := by
    rw [←map_mul,←map_mul,←map_mul,←map_add,←map_sub,D.fork,
      Algebra.smul_def,map_mul,hc,map_sub,hb,hb,Algebra.smul_def]
  pos := by
    rw [←map_mul,D.pos,Algebra.smul_def,map_mul,hc,map_neg,map_sub,hb,hb,Algebra.smul_def]
  neg := by
    rw [←map_mul,D.neg,Algebra.smul_def,map_mul,hc,map_neg,map_add,hb,hb,Algebra.smul_def]

def under (D : Diagram b S) {U : Type v'} [Ring U] [Algebra R U] (g : S →ₐ[R] U) :
    Diagram b U := changeDiagram D (RingHom.id _) g.toRingHom g.commutes (fun _ => rfl)

#print axioms under
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

