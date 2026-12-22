import HigherReconstruction.DiagonalEnhancementHom

/-! The true dg differential of post-multiplication by a closed
argument, with both original grade transports visible. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {A B C : S} {p q t n : ℤ}

theorem actualNativeClosedRightDTransport31 (e : p+1=t) (g : t+q=n)
    (g' : p+q+1=n) (x : (L.hom B C).X p) (z : L.ZMap A B q) :
    L.m g (cast (congrArg (L.hom B C).X e) ((L.hom B C).d p x)) z.val =
      cast (congrArg (L.hom A C).X g') ((L.hom A C).d (p+q) (L.m rfl x z.val)) := by
  cases e
  cases g'
  have h : (L.hom A C).d (p+q) (L.m rfl x z.val) =
      L.m g ((L.hom B C).d p x) z.val := by
    rw [L.leibniz,show (L.hom A B).d q z.val = 0 from z.property,map_zero]
    simp [twist]
  exact h.symm

#print axioms actualNativeClosedRightDTransport31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
