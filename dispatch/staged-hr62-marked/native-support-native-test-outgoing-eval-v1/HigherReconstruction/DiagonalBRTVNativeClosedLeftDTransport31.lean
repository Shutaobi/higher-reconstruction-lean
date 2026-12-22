import HigherReconstruction.DiagonalEnhancementHom

/-! The actual incoming differential of composition by a closed
left operand: multiply by its parity before differentiating. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {A B C : S} {p q t n : ℤ}

theorem actualNativeClosedLeftDTransport31 (e : q+1=t) (g : p+t=n)
    (g' : p+q+1=n) (x : L.ZMap B C p) (z : (L.hom A B).X q) :
    L.m g x.val (cast (congrArg (L.hom A B).X e) ((L.hom A B).d q z)) =
      cast (congrArg (L.hom A C).X g') ((L.hom A C).d (p+q) (twist p (L.m rfl x.val z))) := by
  cases e
  cases g'
  have h : (L.hom A C).d (p+q) (L.m rfl x.val z) =
      twist p (L.m g x.val ((L.hom A B).d q z)) := by
    rw [L.leibniz,show (L.hom B C).d p x.val = 0 from x.property,map_zero,LinearMap.zero_apply,zero_add]
  by_cases s : p%2=0
  · simpa [twist,s] using h.symm
  · have hh : L.m g x.val ((L.hom A B).d q z) =
        -(L.hom A C).d (p+q) (L.m rfl x.val z) := by
      rw [h]
      simp [twist,s]
    simpa [twist,s] using hh

#print axioms actualNativeClosedLeftDTransport31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
