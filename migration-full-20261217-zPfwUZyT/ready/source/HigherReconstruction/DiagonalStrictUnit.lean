import HigherReconstruction.DiagonalCentralAxis

/-!
# The strict comparison takes the literal zero-ary unit to the full unit
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ} (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open BarMarked

theorem one_weight (k I : Type*) [Field k] [Fintype I] : wt ((-1:ℤ)+1) (1 : End k I) := by
  rw [show (-1:ℤ)+1=0 by decide]
  have e := small_wt (unitB (fun (_ : I) => (0 : P k I))).property
  change wt 0 (small k I 1) at e
  rwa [map_one] at e

def strictOne : (source ad).bar.HH (-1) :=
  (source ad).bar.cls (-1) (sectionCycle ad (one_mem (central k T)) (one_weight k I))

omit [CharZero k] in
theorem preserve_counit {A B : Type*} (f : (A →₀ k) →ₗ[k] (B →₀ k)) (w : Words k A) :
    counit k B (diagonal f w) = counit k A w := by
  have e : (counit k B).toLinearMap.comp (diagonal f).toLinearMap =
      (counit k A).toLinearMap := by
    apply ext_word
    intro u
    change counit k B (diagonal f (word u)) = counit k A (word u)
    cases u with
    | nil => rw [word_nil,map_one,map_one,map_one]
    | cons i u => rw [StrictDG.cons,map_mul,diagonal_letter,map_mul,map_mul,
        counit_letter,counit_letter,zero_mul,zero_mul]
  exact LinearMap.congr_fun e w

theorem strict_letter (x : L k T) (hx : DiagonalBar.Grade g p x) :
    decode k ∅ ((toFull ad).f x) = decode k T x := by
  have h : DiagonalBar.Grade g (p+1-1) x := by rwa [add_sub_cancel_right]
  obtain ⟨y,rfl⟩ := (frame ad).onto h
  rw [full_encode,full_decode,frame_decode]
  rfl

theorem comparison_one : (comparison ad).equiv (-1) (strictOne ad) = Vector.one b := by
  apply (comparison ad).spec (a:=sectionCycle ad (p:=-1) (one_mem (central k T))
    (one_weight k I)) (b:=Vector.identityCycle b)
  apply ((comparison ad).joint_iff (sectionCycle ad (p:=-1) (one_mem (central k T))
    (one_weight k I)).property.1 (Vector.identityCycle b).property.1).mpr
  intro w
  let x := centralLetter (p:=-1) (one_mem (central k T)) (one_weight k I)
  have hx : (toFull ad).f x = Vector.zeroLetter (Mono.one (A:=P k I)) := by
    apply injective
    have e : DiagonalBar.Grade g (-1) x := by
      intro i hi
      have t : i.1 = (-1:ℤ)+1 := homogeneous _ hi
      rw [g,t,add_sub_cancel_right]
    rw [strict_letter ad _ e,Vector.read_zero,scalar,map_one]
    exact (decode_center (p:=-1) (one_mem (central k T)) (one_weight k I)).trans (map_one _)
  change corestrict (put g (-1) (Vector.zeroLetter (Mono.one (A:=P k I)))
    (diagonal (toFull ad).f w)) = corestrict (diagonal (toFull ad).f (put g (-1) x w))
  have h (w : Words k (Index k T)) :
      corestrict (diagonal (toFull ad).f w) = (toFull ad).f (corestrict w) :=
    LinearMap.congr_fun (corestrict_diagonal _) w
  rw [put_read,preserve_counit,h,put_read,map_smul,hx]

#print axioms preserve_counit
#print axioms strict_letter
#print axioms comparison_one
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
