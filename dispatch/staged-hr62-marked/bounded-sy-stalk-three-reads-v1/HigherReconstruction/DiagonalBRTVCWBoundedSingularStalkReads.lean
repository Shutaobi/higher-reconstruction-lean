import HigherReconstruction.DiagonalBRTVCWBoundedSingularStalkRead
import HigherReconstruction.DiagonalBRTVSYStalkFirstThetaStalkSupport
import HigherReconstruction.DiagonalBRTVSYStalkGenericDiagram

/-! The exact rows in three relevant degrees of the original stalk
endpoints, and their agreement with the trusted older stage transitions.
No use of the older three-term window as a full functor. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkReads
open StalkBounded (object)
open BoundedSingularStage (Carrier transitionLinear transitionStage)
open BoundedSingularStalkRead (rowRead rowRead_transition)
open GenericDiagram (MinusRows ZeroRows PlusRows shiftMinus shiftZero shiftPlus)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M N : Coh R)

def readMinus : ∀ t, Carrier k (object M) (object N) t (-1) →ₗ[k] MinusRows k M N t
  | 0 => 0
  | t+1 => rowRead k (M:=M) (N:=N) (-1) t (t+1) (by omega)

def readZero (t : ℕ) : Carrier k (object M) (object N) t 0 →ₗ[k] ZeroRows k M N t :=
  rowRead k (M:=M) (N:=N) 0 t t (by omega)

def readPlus (t : ℕ) : Carrier k (object M) (object N) t 1 →ₗ[k] PlusRows k M N t :=
  rowRead k (M:=M) (N:=N) 1 (t+1) t (by omega)

theorem readMinus_step (t : ℕ) :
    (readMinus k M N (t+1)).comp (transitionLinear k (A:=object M) (B:=object N) (-1) t) =
      (shiftMinus k M N t).comp (readMinus k M N t) := by
  apply LinearMap.ext
  intro a
  cases t with
  | zero =>
    have ha : a = 0 :=
      FirstThetaStalkSupport.negative_zero k (M:=M) (N:=N) (by omega : (-1 : ℤ) < 0) a
    simp only [ha, LinearMap.comp_apply, map_zero]
  | succ t =>
    change rowRead k (M:=M) (N:=N) (-1) (t+1) (t+1+1) _
        (transitionStage k (A:=object M) (B:=object N) (-1) (t+1) a) =
      -(GenericRaw.prepend k (M:=M) (N:=N) t (t+1) (rowRead k (M:=M) (N:=N) (-1) t (t+1) _ a))
    have h := rowRead_transition k (M:=M) (N:=N) (-1) t (t+1) (by omega) (by omega) a
    exact h.trans (neg_one_smul k _)

theorem readZero_step (t : ℕ) :
    (readZero k M N (t+1)).comp (transitionLinear k (A:=object M) (B:=object N) 0 t) =
      (shiftZero k M N t).comp (readZero k M N t) := by
  apply LinearMap.ext
  intro a
  change rowRead k (M:=M) (N:=N) 0 (t+1) (t+1) _
      (transitionStage k (A:=object M) (B:=object N) 0 t a) =
    GenericRaw.prepend k (M:=M) (N:=N) t t (rowRead k (M:=M) (N:=N) 0 t t _ a)
  exact (rowRead_transition k (M:=M) (N:=N) 0 t t (by omega) (by omega) a).trans (one_smul k _)

theorem readPlus_step (t : ℕ) :
    (readPlus k M N (t+1)).comp (transitionLinear k (A:=object M) (B:=object N) 1 t) =
      (shiftPlus k M N t).comp (readPlus k M N t) := by
  apply LinearMap.ext
  intro a
  change rowRead k (M:=M) (N:=N) 1 (t+1+1) (t+1) _
      (transitionStage k (A:=object M) (B:=object N) 1 t a) =
    -(GenericRaw.prepend k (M:=M) (N:=N) (t+1) t (rowRead k (M:=M) (N:=N) 1 (t+1) t _ a))
  exact (rowRead_transition k (M:=M) (N:=N) 1 (t+1) t (by omega) (by omega) a).trans (neg_one_smul k _)

#print axioms readMinus_step
#print axioms readZero_step
#print axioms readPlus_step
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkReads
end
