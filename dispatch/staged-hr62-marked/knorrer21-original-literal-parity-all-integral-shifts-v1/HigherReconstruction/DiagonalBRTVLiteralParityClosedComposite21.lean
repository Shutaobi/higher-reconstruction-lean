import HigherReconstruction.DiagonalBRTVLiteralClosedParityRegrade21

/-! Equal-parity regrades of two original closed matrices
preserve their actual closed composite when the old and new
total degrees agree. Injectivity is used only in that same
output degree; no equality of different graded types is made. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable {U V W : Label f} {i j i' j' r : ℤ}
private abbrev literalRegradeCompTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalRegradeCompTable21 φ f
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

theorem literalClosedParityRegrade_zcompSameTotal21
    (e : i+j=r) (e' : i'+j'=r) (hi : i'%2=i%2) (hj : j'%2=j%2)
    (a : (L₀).ZMap V W i) (b : (L₀).ZMap U V j) :
    (L₀).zcomp e' (literalClosedParityRegrade21 φ hi a) (literalClosedParityRegrade21 φ hj b) =
      (L₀).zcomp e a b := by
  apply Subtype.ext
  apply Subtype.ext
  change raw φ ((L₀).m e' (literalClosedParityRegrade21 φ hi a).val
      (literalClosedParityRegrade21 φ hj b).val) =
    raw φ ((L₀).m e a.val b.val)
  calc
    _ = raw φ (literalClosedParityRegrade21 φ hi a).val *
          raw φ (literalClosedParityRegrade21 φ hj b).val :=
      entry_mul φ e' (literalClosedParityRegrade21 φ hi a).val
        (literalClosedParityRegrade21 φ hj b).val
    _ = raw φ a.val * raw φ b.val := by
      rw [literalClosedParityRegrade_raw21 φ hi a,literalClosedParityRegrade_raw21 φ hj b]
    _ = _ := (entry_mul φ e a.val b.val).symm

#print axioms literalClosedParityRegrade_zcompSameTotal21
end HigherReconstruction.PointRecovery.Morita.Z2
end
