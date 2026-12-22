import HigherReconstruction.DiagonalBRTVLiteralParityClosedComposite21
import HigherReconstruction.DiagonalBRTVShiftFromClosedInversePair21

/-! At any even integer degree, the original literal label is
its own shift. Regrade its own closed identity to n and -n
and retain the original identity composites in degree zero. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q : Label f)
private abbrev literalEvenOriginalShiftTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalEvenOriginalShiftTable21 φ f
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

private def literalEvenShiftOneAtZero21 : (L₀).ZMap Q Q 0 :=
  ⟨(L₀).id Q,(L₀).closed Q⟩

theorem literalClosedIdentity_selfCompForEvenShift21 :
    (L₀).zcomp (zero_add (0:ℤ)) (literalEvenShiftOneAtZero21 φ Q)
        (literalEvenShiftOneAtZero21 φ Q) = literalEvenShiftOneAtZero21 φ Q := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  change raw φ ((L₀).m (zero_add (0:ℤ)) ((L₀).id Q) ((L₀).id Q)) = raw φ ((L₀).id Q)
  rw [entry_mul,entry_id,Matrix.one_mul]

theorem literalSameLabelEvenShift21 (n : ℤ) (hn : n%2=0) :
    (L₀).Shift Q Q n := by
  have ep : n%2=(0:ℤ)%2 := by omega
  have en : (-n)%2=(0:ℤ)%2 := by omega
  let one := literalEvenShiftOneAtZero21 φ Q
  let a : (L₀).ZMap Q Q n := literalClosedParityRegrade21 φ ep one
  let b : (L₀).ZMap Q Q (-n) := literalClosedParityRegrade21 φ en one
  have h₀ : (L₀).zcomp (zero_add (0:ℤ)) one one = one :=
    literalClosedIdentity_selfCompForEvenShift21 φ Q
  have hb : (L₀).zcomp (neg_add_cancel n) b a = one :=
    (literalClosedParityRegrade_zcompSameTotal21 φ (zero_add (0:ℤ)) (neg_add_cancel n) en ep one one).trans h₀
  have ha : (L₀).zcomp (add_neg_cancel n) a b = one :=
    (literalClosedParityRegrade_zcompSameTotal21 φ (zero_add (0:ℤ)) (add_neg_cancel n) ep en one one).trans h₀
  exact Table.shift_of_closedInversePair21 (L₀) n a b hb ha

#print axioms literalClosedIdentity_selfCompForEvenShift21
#print axioms literalSameLabelEvenShift21
end HigherReconstruction.PointRecovery.Morita.Z2
end
