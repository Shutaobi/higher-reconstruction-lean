import HigherReconstruction.DiagonalBRTVLiteralCochainParityRegrade21

/-! The original differential at two equal-parity degrees has
the same actual matrix entries after regrading. Equality is only
of the extracted matrices, not of differently graded cochains.
Thus an actual closed cochain remains closed at the new degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable {Q T : Label f} {m n : ℤ}
private abbrev literalRegradeClosedTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalRegradeClosedTable21 φ f
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

theorem literalCochainParityRegrade_dRaw21 (e : m%2=n%2) (x : ((L₀).hom Q T).X n) :
    raw φ (((L₀).hom Q T).d m (literalCochainParityRegrade21 φ e x)) =
      raw φ (((L₀).hom Q T).d n x) := by
  rw [entry_d,entry_d,literalCochainParityRegrade_raw21,literalTwist_eq_of_parity21 e]

def literalClosedParityRegrade21 (e : m%2=n%2) (x : (L₀).ZMap Q T n) :
    (L₀).ZMap Q T m := by
  refine ⟨literalCochainParityRegrade21 φ e x.val,?_⟩
  apply Subtype.ext
  have hx : ((L₀).hom Q T).d n x.val = 0 := x.property
  have hr := congrArg (raw φ (q:=Q) (r:=T) (n:=n+1)) hx
  exact (literalCochainParityRegrade_dRaw21 φ e x.val).trans hr

theorem literalClosedParityRegrade_raw21 (e : m%2=n%2) (x : (L₀).ZMap Q T n) :
    raw φ (literalClosedParityRegrade21 φ e x).val = raw φ x.val := rfl

#print axioms literalCochainParityRegrade_dRaw21
#print axioms literalClosedParityRegrade21
#print axioms literalClosedParityRegrade_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
