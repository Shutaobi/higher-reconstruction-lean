import HigherReconstruction.DiagonalBRTVLiteralCokerConnectingStepPostHits31

/-! Descend along the actual original finite normalized alternation,
without a shift functor on qPerf. At zero use the original native
stalk-zero-shift isomorphism and at successors the given step. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F) (a : Affine F)

theorem actualLiteralCokerConnectingIterate_postHits31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) (source target : Bool) (n : ℕ) :
    Function.Surjective (fun b : (qAc R).obj (object (actualLiteralConnectingCokerAt31 s Q source 0)) ⟶
      (qAc R).obj (object (actualLiteralConnectingParityCoker31 s T target)) =>
        b ≫ actualLiteralCokerConnectingIterate31 s T a target n) := by
  induction n with
  | zero =>
      rw [actualLiteralCokerConnectingIterate_zero31]
      intro x
      let E := (qAc R).mapIso (actualNativeStalkZeroShiftIso31 (actualLiteralConnectingParityCoker31 s T target))
      refine ⟨x ≫ E.inv,?_⟩
      change (x ≫ E.inv) ≫ E.hom = x
      rw [CategoryTheory.Category.assoc, E.inv_hom_id]
      exact CategoryTheory.Category.comp_id x
  | succ n ih =>
      intro x
      obtain ⟨y,hy⟩ := actualLiteralCokerConnectingStep_postHits31 s Q T a hLift source
        (actualLiteralConnectingParityAt31 target n) (actualLiteralConnectingShiftIndex31 n) n
        (actualLiteralConnectingShiftIndex_nat31 n) x
      obtain ⟨z,hz⟩ := ih y
      refine ⟨z,?_⟩
      let δ := actualLiteralConnectingParityStep31 s T a
        (actualLiteralConnectingParityAt31 target n) (actualLiteralConnectingShiftIndex31 n)
      change y ≫ δ = x at hy
      change z ≫ actualLiteralCokerConnectingIterate31 s T a target n = y at hz
      change z ≫ actualLiteralCokerConnectingIterate31 s T a target (n+1) = x
      rw [actualLiteralCokerConnectingIterate_succ31]
      calc
        _ = (z ≫ actualLiteralCokerConnectingIterate31 s T a target n) ≫ δ :=
          (CategoryTheory.Category.assoc _ _ _).symm
        _ = x := (congrArg (fun t => t ≫ δ) hz).trans hy

theorem actualLiteralCokerConnectingIterateNat_postHits31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) (source target : Bool) (n : ℕ) :
    Function.Surjective (fun b : (qAc R).obj (object (actualLiteralConnectingCokerAt31 s Q source 0)) ⟶
      (qAc R).obj (object (actualLiteralConnectingParityCoker31 s T target)) =>
        b ≫ actualLiteralCokerConnectingIterateNat31 s T a target n) := by
  intro x
  let E := actualLiteralConnectingLevelNatIso31 s T target n
  obtain ⟨y,hy⟩ := actualLiteralCokerConnectingIterate_postHits31 s Q T a hLift source target n (x ≫ E.inv)
  refine ⟨y,?_⟩
  change y ≫ actualLiteralCokerConnectingIterate31 s T a target n = x ≫ E.inv at hy
  change y ≫ (actualLiteralCokerConnectingIterate31 s T a target n ≫ E.hom) = x
  calc
    _ = (y ≫ actualLiteralCokerConnectingIterate31 s T a target n) ≫ E.hom :=
      (CategoryTheory.Category.assoc _ _ _).symm
    _ = (x ≫ E.inv) ≫ E.hom := congrArg (fun t => t ≫ E.hom) hy
    _ = x ≫ 𝟙 _ := (CategoryTheory.Category.assoc _ _ _).trans
      (congrArg (fun t => x ≫ t) E.inv_hom_id)
    _ = x := CategoryTheory.Category.comp_id x

#print axioms actualLiteralCokerConnectingIterate_postHits31
#print axioms actualLiteralCokerConnectingIterateNat_postHits31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
