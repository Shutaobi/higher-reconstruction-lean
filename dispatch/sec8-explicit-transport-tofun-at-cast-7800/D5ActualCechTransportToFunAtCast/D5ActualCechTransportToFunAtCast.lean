import D5ActualCechNamedQuotientTypeTransport

/-! The underlying function of the same additive transport, stated
without a function coercion and with both casts explicitly typed.
This is a component identity, not a comparison of bundled maps. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u v

theorem actualTypeTransportAddEquiv_toFunAtCast {A A' : Type u} {B B' : Type v}
    (h : A = A') (k : B = B') (a : Add A') (b : Add B')
    (e : @AddEquiv A' B' a b) (y : A') :
    @Eq B
      ((@AddEquiv.toEquiv A B (actualTypeTransportAdd h a) (actualTypeTransportAdd k b)
          (actualTypeTransportAddEquiv h k a b e)).toFun (@cast A' A h.symm y))
      (@cast B' B k.symm ((@AddEquiv.toEquiv A' B' a b e).toFun y)) := by
  cases h
  cases k
  rfl

#print axioms actualTypeTransportAddEquiv_toFunAtCast
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
