import HigherReconstruction.HHBarCharPolyJetMixedHomRead31
import HigherReconstruction.HHBarCharPolyJetMixedDifferential31

/-! Transport through the actual native Hom equivalence, and independently
read that differential as the old graded commutator on both restrictions. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (i j : Bool) (N : ℕ) (n : ℤ)

private theorem mixed_pmul_move_output31 (a c l : Bool) {p q m m' : ℤ}
    (e : p + q = m) (s : m = m')
    (x : M.literalPolyJetHomTerm31 S h c l N p) (y : M.literalPolyJetHomTerm31 S h a c N q) :
    M.literalPolyJetMove31 S h a l N s (M.literalPolyJetPMul31 S h a c l N e x y) =
      M.literalPolyJetPMul31 S h a c l N (e.trans s) x y := by
  subst m'
  rfl

def literalPolyJetRightNaturalCochain31 : Cochain (RelativeJetRing k N) where
  X q := ↥(M.literalPolyJetRightNaturalSub31 S h i j N q)
  d q := (M.literalPolyJetMixedReadEquiv31 S h i j N (q + 1)).toLinearMap.comp
    (((M.literalPolyJetArrows31 S h i j N).d q).comp
      (M.literalPolyJetMixedReadEquiv31 S h i j N q).symm.toLinearMap)
  dd q F := by
    let C := M.literalPolyJetArrows31 S h i j N
    let e := M.literalPolyJetMixedReadEquiv31 S h i j N
    change e (q + 1 + 1) (C.d (q + 1)
      ((e (q + 1)).symm (e (q + 1) (C.d q ((e q).symm F))))) = 0
    rw [LinearEquiv.symm_apply_apply, C.dd, map_zero]

theorem literalPolyJetMixedRead_d31 (x : M.literalPolyJetHomTerm31 S h i j N n) :
    (M.literalPolyJetRightNaturalCochain31 S h i j N).d n
        (M.literalPolyJetMixedReadEquiv31 S h i j N n x) =
      M.literalPolyJetMixedReadEquiv31 S h i j N (n + 1)
        ((M.literalPolyJetArrows31 S h i j N).d n x) := by
  let C := M.literalPolyJetArrows31 S h i j N
  let e := M.literalPolyJetMixedReadEquiv31 S h i j N
  change e (n + 1) (C.d n ((e n).symm (e n x))) = e (n + 1) (C.d n x)
  rw [LinearEquiv.symm_apply_apply]

def literalPolyJetMixedToNaturalChain31 :
    Chain (M.literalPolyJetArrows31 S h i j N) (M.literalPolyJetRightNaturalCochain31 S h i j N) where
  app q := (M.literalPolyJetMixedReadEquiv31 S h i j N q).toLinearMap
  comm q x := M.literalPolyJetMixedRead_d31 S h i j N q x

def literalPolyJetNaturalToMixedChain31 :
    Chain (M.literalPolyJetRightNaturalCochain31 S h i j N) (M.literalPolyJetArrows31 S h i j N) where
  app q := (M.literalPolyJetMixedReadEquiv31 S h i j N q).symm.toLinearMap
  comm q F := by
    let C := M.literalPolyJetArrows31 S h i j N
    let e := M.literalPolyJetMixedReadEquiv31 S h i j N
    change C.d q ((e q).symm F) = (e (q + 1)).symm (e (q + 1) (C.d q ((e q).symm F)))
    rw [LinearEquiv.symm_apply_apply]

theorem literalPolyJetMixedChain_inverse31 (x : M.literalPolyJetHomTerm31 S h i j N n)
    (F : ↥(M.literalPolyJetRightNaturalSub31 S h i j N n)) :
    (M.literalPolyJetNaturalToMixedChain31 S h i j N).app n
        ((M.literalPolyJetMixedToNaturalChain31 S h i j N).app n x) = x ∧
    (M.literalPolyJetMixedToNaturalChain31 S h i j N).app n
        ((M.literalPolyJetNaturalToMixedChain31 S h i j N).app n F) = F :=
  ⟨(M.literalPolyJetMixedReadEquiv31 S h i j N n).symm_apply_apply x,
    (M.literalPolyJetMixedReadEquiv31 S h i j N n).apply_symm_apply F⟩

theorem literalPolyJetNaturalD_commutator31
    (F : ↥(M.literalPolyJetRightNaturalSub31 S h i j N n))
    (a : Bool) (p : ℤ) (y : M.literalPolyJetHomTerm31 S h a i N p) :
    M.literalPolyJetMove31 S h a j N (show (n + 1) + p = n + p + 1 by omega)
        ((show ↥(M.literalPolyJetRightNaturalSub31 S h i j N (n + 1)) from
          (M.literalPolyJetRightNaturalCochain31 S h i j N).d n F).val a p y) =
      (M.literalPolyJetArrows31 S h a j N).d (n + p) (F.val a p y) -
        twist n (M.literalPolyJetMove31 S h a j N (show n + (p + 1) = n + p + 1 by omega)
          (F.val a (p + 1) ((M.literalPolyJetArrows31 S h a i N).d p y))) := by
  obtain ⟨x, rfl⟩ := (M.literalPolyJetMixedReadEquiv31 S h i j N n).surjective F
  rw [M.literalPolyJetMixedRead_d31 S h i j N n x]
  simpa only [M.literalPolyJetMixedRead_apply31, mixed_pmul_move_output31] using
    (M.literalPolyJetMixedD_leftMul31 S h a i j N (rfl : n + p = n + p) x y).symm

theorem literalPolyJetMixedRead_endpoint_unit31 (a : Bool) (p : ℤ)
    (y : M.literalPolyJetHomTerm31 S h a i N p) :
    M.literalPolyJetMove31 S h a i N (zero_add p)
      ((M.literalPolyJetMixedReadEquiv31 S h i i N 0
        (M.literalPolyJetUnit31 S h i N)).val a p y) = y := by
  simpa only [M.literalPolyJetMixedRead_apply31, mixed_pmul_move_output31] using
    (M.literalPolyJetPMul_unit31 S h a i N p y).1

#print axioms literalPolyJetMixedChain_inverse31
#print axioms literalPolyJetNaturalD_commutator31
#print axioms literalPolyJetMixedRead_endpoint_unit31
end HigherReconstruction.Characteristic.K.Axis.Omission
