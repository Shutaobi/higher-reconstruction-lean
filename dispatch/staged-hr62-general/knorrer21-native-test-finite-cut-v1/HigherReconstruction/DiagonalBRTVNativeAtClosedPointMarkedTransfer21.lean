import HigherReconstruction.DiagonalKnorrerSupport

/-! Transfer the literal degree-zero predicate along a genuine given
dg Route with the already checked residue mark. This does not construct
the mark or infer thick preservation from an unmarked H⁰ functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open PointRecovery.Morita
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]

theorem nativeAtClosedPoint_of_markedRoute21
    {C : PointRecovery.Morita.Category.{u,u,u+1} k} (S : Singularity k R)
    (r : Route C S.model) (K : C.Obj) (m : r.carries K S.residue)
    (h : ∀ X : C.Obj, C.dg.Hull K X ↔ FiniteDimensional k (C.dg.Hom X X 0)) :
    AtClosedPoint S := by
  intro y
  obtain ⟨x,hx⟩ := r.total.2 y
  exact (r.hull_iff m hx).symm.trans ((h x).trans (r.fin hx 0))

#print axioms nativeAtClosedPoint_of_markedRoute21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
end
