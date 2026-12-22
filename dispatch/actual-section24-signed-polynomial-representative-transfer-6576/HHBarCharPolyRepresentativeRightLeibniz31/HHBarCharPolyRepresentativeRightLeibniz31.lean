import HigherReconstruction.HHBarCharCell

/-! A signed Leibniz equality transfers through an injective additive read.
Its concrete cell, right coefficient, and degree casts are not arguments to
this proof kernel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Envelope

theorem representativeSign_map31 {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (q : V →+ W) (n : ℤ) (x : V) : q (sign n x) = sign n (q x) := by
  unfold sign
  split
  · rfl
  · exact map_neg q x

theorem representativeRightLeibnizTransfer31 {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (q : V →+ W) (hq : Function.Injective q) (n : ℤ)
    {x y z : V} {a b c : W}
    (hx : q x = a) (hy : q y = b) (hz : q z = c)
    (hRaw : a = b + sign n c) :
    x = y + sign n z := by
  apply hq
  rw [hx, map_add, representativeSign_map31, hy, hz]
  exact hRaw

#print axioms representativeSign_map31
#print axioms representativeRightLeibnizTransfer31
end HigherReconstruction.Characteristic.Envelope
