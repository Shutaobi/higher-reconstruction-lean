import HigherReconstruction.DiagonalBRTVSYStalkGenericLimit
import HigherReconstruction.DiagonalBRTVSYStalkGenericZeroIngress

/-!
# Degree-zero cohomology of the actual three-term limit window

Only the three adjacent degrees of the verified normalized limit
are used. The known stage-zero ingress is instantiated with the actual
differential, giving the class of the specified original augmentation.
No assertion about the remaining dg degrees or comparison is made.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericLimitHZero

open GenericLimit (MinusLimit ZeroLimit PlusLimit jZero jPlus dIn dOut dOut_apply_of limit_dd)
open DiagonalTower (Cochain)
open DiagonalClasses (H)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M N : Coh R)

abbrev Window : ℤ → Type u
  | .negSucc 0 => MinusLimit k M N
  | .ofNat 0 => ZeroLimit k M N
  | .ofNat 1 => PlusLimit k M N
  | _ => GenericTransition.MinusStart k

instance windowGroup (z : ℤ) : AddCommGroup (Window k M N z) := by
  cases z with
  | negSucc p =>
      cases p with
      | zero => exact inferInstanceAs (AddCommGroup (MinusLimit k M N))
      | succ p => exact inferInstanceAs (AddCommGroup (GenericTransition.MinusStart k))
  | ofNat p =>
      cases p with
      | zero => exact inferInstanceAs (AddCommGroup (ZeroLimit k M N))
      | succ p =>
          cases p with
          | zero => exact inferInstanceAs (AddCommGroup (PlusLimit k M N))
          | succ p => exact inferInstanceAs (AddCommGroup (GenericTransition.MinusStart k))

instance windowModule (z : ℤ) : Module k (Window k M N z) := by
  cases z with
  | negSucc p =>
      cases p with
      | zero => exact inferInstanceAs (Module k (MinusLimit k M N))
      | succ p => exact inferInstanceAs (Module k (GenericTransition.MinusStart k))
  | ofNat p =>
      cases p with
      | zero => exact inferInstanceAs (Module k (ZeroLimit k M N))
      | succ p =>
          cases p with
          | zero => exact inferInstanceAs (Module k (PlusLimit k M N))
          | succ p => exact inferInstanceAs (Module k (GenericTransition.MinusStart k))

def differential : ∀ z, Window k M N z →ₗ[k] Window k M N (z+1)
  | .negSucc 0 => dIn k M N
  | .ofNat 0 => dOut k M N
  | _ => 0

theorem differential_dd (z : ℤ) (x : Window k M N z) :
    differential k M N (z+1) (differential k M N z x) = 0 := by
  cases z with
  | ofNat p => cases p <;> rfl
  | negSucc p =>
      cases p with
      | zero => exact LinearMap.congr_fun (limit_dd k M N) x
      | succ p =>
          change differential k M N (Int.negSucc (p+1)+1) 0 = 0
          exact map_zero _

def cochainWindow : Cochain.{u,u} k where
  X := Window k M N
  d := differential k M N
  dd := differential_dd k M N

/-- In the actual module direct limit, the stage-zero injection
takes the named first differential to the cochain differential. -/
theorem stageZero_square (g : Row k M N 0) :
    (cochainWindow k M N).d 0 (jZero k M N 0 g) =
      jPlus k M N 0 (outgoingZero k g) := by
  change dOut k M N (jZero k M N 0 g) = jPlus k M N 0 (outgoingZero k g)
  rw [dOut_apply_of]
  change jPlus k M N 0 (GenericTransition.dZero k M (N:=N) 0 g) =
    jPlus k M N 0 (outgoingZero k g)
  rw [GenericZeroIngress.dZero_start]

/-- The actual finite ordinary map, taken to its stage-zero cohomology class. -/
def classOf (f : M.M →ₗ[R] N.M) : H (cochainWindow k M N) 0 :=
  classAfterStageZero k (cochainWindow k M N) (jZero k M N 0) (jPlus k M N 0)
    (stageZero_square k M N) f

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

/-- The existing canonical ingress on the actual original comparison
map, specialized to the actual module colimit window. -/
def selectedAugmentation (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    H (cochainWindow k (s.cokernel (point hb)) (Coh.residue R)) 0 :=
  augmentationClass k s h hb (cochainWindow k (s.cokernel (point hb)) (Coh.residue R))
    (jZero k (s.cokernel (point hb)) (Coh.residue R) 0)
    (jPlus k (s.cokernel (point hb)) (Coh.residue R) 0)
    (stageZero_square k (s.cokernel (point hb)) (Coh.residue R))

theorem selectedAugmentation_actual (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    selectedAugmentation k s h hb =
      classOf k (s.cokernel (point hb)) (Coh.residue R) (s.comparison h hb) := rfl

#print axioms differential_dd
#print axioms stageZero_square
#print axioms classOf
#print axioms selectedAugmentation_actual

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericLimitHZero
end
