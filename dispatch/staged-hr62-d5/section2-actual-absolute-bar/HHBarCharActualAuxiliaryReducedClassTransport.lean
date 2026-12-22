import HigherReconstruction.DiagonalDGAClasses

/-! The exact cohomology map of restriction followed by a specified
chain map carries a cycle to the class of its literal restricted image. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA

open DiagonalTower DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
  {D : Cochain.{v,w} R} {E : Cochain.{u,w} k}

def reducedClassTransport (φ : k →+* R)
    (f : Chain (DiagonalTensor.forget φ D) E) (m : ℤ) :
    H D m → H E m :=
  fun z => onH f m (reduceH φ D m z)

theorem reducedClassTransport_cls (φ : k →+* R)
    (f : Chain (DiagonalTensor.forget φ D) E) (m : ℤ) (z : cycles D m) :
    reducedClassTransport φ f m (cls D m z) =
      cls E m (onCycles f m (reduceCycle φ z)) := by
  rw [reducedClassTransport,reduceH_cls,onH_cls]

theorem reducedClassTransport_surjective (φ : k →+* R)
    (f : Chain (DiagonalTensor.forget φ D) E) (m : ℤ) (hf : Quasi f) :
    Function.Surjective (reducedClassTransport φ f m) :=
  ((onH_bij f hf m).2).comp (reduceH φ D m).surjective

#print axioms reducedClassTransport_cls
#print axioms reducedClassTransport_surjective
end HigherReconstruction.DiagonalDGA
