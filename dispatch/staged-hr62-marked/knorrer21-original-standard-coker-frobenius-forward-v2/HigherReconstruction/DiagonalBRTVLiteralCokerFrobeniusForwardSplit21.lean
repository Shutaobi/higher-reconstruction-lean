import HigherReconstruction.DiagonalBRTVLiteralGrSplitParityCoker21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21
import HigherReconstruction.DiagonalBRTVLiteralEntryCokDepth31

/-! Forward geometric closure rules on actual finite modules over R.
The rules concern stable retractions and ordinary short exact rows.
They do not refer to an MF cone, labelled Test, nonfree-locus order,
or an alternative enhancement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]

def actualCohMCMDepth21 (d : ℕ) (M : Coh R) : Prop :=
  Subsingleton M.M ∨ Depth.AtLeast R M.M d

/-- These are the three forward rules obeyed by the inverse image
of a stable MCM thick predicate. At the geometric application,
d is the dimension of this R. The projective-middle row uses the
actual stable suspension of its left term, not an absolute injective. -/
structure ActualCohFrobeniusForwardClosed21 (d : ℕ) (Pred : Coh R → Prop) : Prop where
  retract {A B : Coh R} :
    actualCohMCMDepth21 d A → actualCohMCMDepth21 d B →
    literalOriginalCokerStableRetract21 A B → Pred B → Pred A
  freeQuotient {A J B : Coh R} (j : A.M →ₗ[R] J.M) (q : J.M →ₗ[R] B.M) :
    actualCohMCMDepth21 d A → actualCohMCMDepth21 d B → Module.Free R J.M →
    (Function.Injective j ∧ Function.Surjective q ∧ Function.Exact j q) →
    Pred A → Pred B
  extension {A E B : Coh R} (i : A.M →ₗ[R] E.M) (p : E.M →ₗ[R] B.M) :
    actualCohMCMDepth21 d A → actualCohMCMDepth21 d E → actualCohMCMDepth21 d B →
    (Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p) →
    Pred A → Pred B → Pred E

def actualCohFrobeniusForwardHull21 (d : ℕ) (A B : Coh R) : Prop :=
  ∀ Pred : Coh R → Prop, ActualCohFrobeniusForwardClosed21 d Pred → Pred A → Pred B

variable {k I : Type u} [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (aAff : Affine F) (d : ℕ) (hBase : Depth.AtLeast R R d)
variable {Pred : Coh R → Prop}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include aAff hBase in
theorem literalCokerFrobeniusShiftClosed21
    (hp : ActualCohFrobeniusForwardClosed21 d Pred)
    (Q : Factor (P k I) F) (hQ : Pred (s.entryCok Q)) :
    Pred (s.entryCok (Factor.literalSuspendFactor31 Q)) := by
  have h := literalSignedShift_shortExactFreeR21 s Q aAff
  exact hp.freeQuotient (literalShiftInclR31 s Q) (literalSignedShiftQuotientR21 s Q)
    (s.literalEntryCokDepth31 aAff Q d hBase)
    (s.literalEntryCokDepth31 aAff (Factor.literalSuspendFactor31 Q) d hBase)
    h.1 h.2 hQ

private abbrev literalCokerFrobeniusForwardTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalCokerFrobeniusForwardTable21 F

include aAff hBase in
theorem literalCokerFrobeniusGrSplitClosed21
    (hp : ActualCohFrobeniusForwardClosed21 d Pred)
    {Q T : Z2.Label F} {n : ℤ} (e : (ℒ).GrSplit Q T n)
    (hT : Pred (s.entryCok T.down)) : Pred (s.entryCok Q.down) := by
  by_cases he : n%2=0
  · have r := s.literalGrSplit_actualParityShiftCokerRetract21 aAff.nonzerodivisor e
    rw [if_pos he] at r
    exact hp.retract (s.literalEntryCokDepth31 aAff Q.down d hBase)
      (s.literalEntryCokDepth31 aAff T.down d hBase) r hT
  · have ho : n%2=1 := by omega
    rcases T with ⟨B⟩
    let BT : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 B)
    have hs : (ℒ).Shift BT (ULift.up B) n :=
      Z2.literalSameSignedSuspensionOddShift21 φ₀ B n ho
    have h₀ : (ℒ).GrSplit Q BT 0 :=
      (Table.GrSplit.zero (ℒ) Q BT).mpr (Table.GrSplit.of_shift e hs)
    have r : literalOriginalCokerStableRetract21 (s.entryCok Q.down) (s.entryCok BT.down) :=
      (s.literalGrSplit_zero_iff_actualCokerRetract21 (Q:=Q) (T:=BT) aAff.nonzerodivisor).mp h₀
    exact hp.retract (s.literalEntryCokDepth31 aAff Q.down d hBase)
      (s.literalEntryCokDepth31 aAff BT.down d hBase) r
      (literalCokerFrobeniusShiftClosed21 s aAff d hBase hp B hT)

#print axioms ActualCohFrobeniusForwardClosed21
#print axioms actualCohFrobeniusForwardHull21
#print axioms literalCokerFrobeniusShiftClosed21
#print axioms literalCokerFrobeniusGrSplitClosed21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
