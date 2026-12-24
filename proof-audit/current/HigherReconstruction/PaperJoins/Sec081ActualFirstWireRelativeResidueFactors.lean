import D5GeoKMUniversalFirstActualVCutForward
import HigherReconstruction.PaperJoins.Sec081ActualRelativePolynomialFirstJet
import Mathlib.Tactic.Ring

/-! The common original KM hypersurface numerator, in the actual first
two blowup charts before quotient. Flatten only the existing chart
variable A or B together with V/Z and the same ordered roots. The
actual strict-transform equation removes exactly the factor appearing
in the relative Jacobian; an actual map to each verified chart reads
these substitutions. No canonical divisor equality is an assumption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open MvPolynomial HigherReconstruction.RelativeJets81
universe u
variable (K : Type u) [Field K]
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

abbrev FirstWireRelativePoly81 := MvPolynomial (Option OldUParam) K

def firstWireRelativeBase81 : OldUBase K →+* FirstWireRelativePoly81 K :=
  (MvPolynomial.rename (some : OldUParam → Option OldUParam)).toRingHom

def firstWireRelativeA81 : FirstWireRelativePoly81 K := MvPolynomial.X none
def firstWireRelativeRatio81 : FirstWireRelativePoly81 K :=
  MvPolynomial.X (some OldUParam.v)

private def firstWireRelativeUVar81 : Bool → FirstWireRelativePoly81 K
  | false => firstWireRelativeA81 K + firstWireRelativeBase81 K (oldUP K)
  | true => firstWireRelativeRatio81 K * firstWireRelativeA81 K +
      firstWireRelativeBase81 K (oldUS K)

private def firstWireRelativeVVar81 : Bool → FirstWireRelativePoly81 K
  | false => firstWireRelativeRatio81 K * firstWireRelativeA81 K +
      firstWireRelativeBase81 K (oldUP K)
  | true => firstWireRelativeA81 K + firstWireRelativeBase81 K (oldUS K)

def actualFirstWireRelativeULift81 : FirstUProduct K →+* FirstWireRelativePoly81 K :=
  MvPolynomial.eval₂Hom (firstWireRelativeBase81 K) (firstWireRelativeUVar81 K)

def actualFirstWireRelativeVLift81 : FirstUProduct K →+* FirstWireRelativePoly81 K :=
  MvPolynomial.eval₂Hom (firstWireRelativeBase81 K) (firstWireRelativeVVar81 K)

private theorem relativeWireU_C81 (a : OldUBase K) :
    actualFirstWireRelativeULift81 K (MvPolynomial.C a) = firstWireRelativeBase81 K a :=
  MvPolynomial.eval₂Hom_C _ _ _
private theorem relativeWireV_C81 (a : OldUBase K) :
    actualFirstWireRelativeVLift81 K (MvPolynomial.C a) = firstWireRelativeBase81 K a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem relativeWireU_X81 :
    actualFirstWireRelativeULift81 K (firstUProdX K) =
      firstWireRelativeA81 K + firstWireRelativeBase81 K (oldUP K) :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem relativeWireU_Y81 :
    actualFirstWireRelativeULift81 K (firstUProdY K) =
      firstWireRelativeRatio81 K * firstWireRelativeA81 K + firstWireRelativeBase81 K (oldUS K) :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem relativeWireV_X81 :
    actualFirstWireRelativeVLift81 K (firstUProdX K) =
      firstWireRelativeRatio81 K * firstWireRelativeA81 K + firstWireRelativeBase81 K (oldUP K) :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem relativeWireV_Y81 :
    actualFirstWireRelativeVLift81 K (firstUProdY K) =
      firstWireRelativeA81 K + firstWireRelativeBase81 K (oldUS K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

def actualFirstWireRelativeUStrict81 : FirstWireRelativePoly81 K :=
  firstWireRelativeA81 K * firstWireRelativeBase81 K (oldUH K) +
    firstWireRelativeBase81 K (2 * (oldUP K + oldUV K * oldUQ K))

def actualFirstWireRelativeVStrict81 : FirstWireRelativePoly81 K :=
  (firstWireRelativeA81 K + 2 * firstWireRelativeBase81 K (firstVParamG K)) *
    firstWireRelativeBase81 K (oldUZ K + oldUV K ^ 2) +
    2 * firstWireRelativeBase81 K (firstVParamProduct K)

private theorem relativeBase_readRatio81 :
    firstWireRelativeBase81 K (oldUV K) = firstWireRelativeRatio81 K := by
  simp [firstWireRelativeBase81,oldUV,firstWireRelativeRatio81]

theorem originalActualFirstWireRelativeUFactor81 :
    actualFirstWireRelativeULift81 K (firstUProdF K) =
      firstWireRelativeA81 K * actualFirstWireRelativeUStrict81 K := by
  unfold firstUProdF firstUProdA firstUProdB firstUProdC firstUProdD actualFirstWireRelativeUStrict81
  rw [oldUQ_original]
  simp only [map_add,map_sub,map_mul,map_ofNat,relativeWireU_C81,
    relativeWireU_X81,relativeWireU_Y81]
  unfold oldUH
  simp only [map_add,map_mul,map_pow,map_one,relativeBase_readRatio81]
  ring

theorem originalActualFirstWireRelativeVFactor81 :
    actualFirstWireRelativeVLift81 K (firstUProdF K) =
      firstWireRelativeA81 K * actualFirstWireRelativeVStrict81 K := by
  unfold firstUProdF firstUProdA firstUProdB firstUProdC firstUProdD actualFirstWireRelativeVStrict81
  rw [firstVParamProduct_monic, oldUQ_original]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,relativeWireV_C81,
    relativeWireV_X81,relativeWireV_Y81,relativeBase_readRatio81]
  ring

private def actualFirstRelativeUDown81 : FirstWireRelativePoly81 K →+* OldUChart K :=
  MvPolynomial.eval₂Hom ((oldUCoeff K).comp MvPolynomial.C)
    (fun j => match j with
      | none => oldUA K
      | some r => oldUCoeff K (MvPolynomial.X r))

def actualFirstRelativeVDown81 : FirstWireRelativePoly81 K →+* OldVChart K :=
  MvPolynomial.eval₂Hom ((firstVBaseToOldV K).comp MvPolynomial.C)
    (fun j => match j with
      | none => originalOldVB K
      | some r => firstVBaseToOldV K (MvPolynomial.X r))

private theorem relativeUDown_base81 :
    (actualFirstRelativeUDown81 K).comp (firstWireRelativeBase81 K) = oldUCoeff K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change actualFirstRelativeUDown81 K (MvPolynomial.rename some (MvPolynomial.C a)) =
      oldUCoeff K (MvPolynomial.C a)
    rw [MvPolynomial.rename_C]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro j
    change actualFirstRelativeUDown81 K (MvPolynomial.rename some (MvPolynomial.X j)) =
      oldUCoeff K (MvPolynomial.X j)
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _

theorem relativeVDown_base81 :
    (actualFirstRelativeVDown81 K).comp (firstWireRelativeBase81 K) = firstVBaseToOldV K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change actualFirstRelativeVDown81 K (MvPolynomial.rename some (MvPolynomial.C a)) =
      firstVBaseToOldV K (MvPolynomial.C a)
    rw [MvPolynomial.rename_C]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro j
    change actualFirstRelativeVDown81 K (MvPolynomial.rename some (MvPolynomial.X j)) =
      firstVBaseToOldV K (MvPolynomial.X j)
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem relativeUDown_A81 :
    actualFirstRelativeUDown81 K (firstWireRelativeA81 K) = oldUA K :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem relativeUDown_ratio81 :
    actualFirstRelativeUDown81 K (firstWireRelativeRatio81 K) = oldUCoeff K (oldUV K) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem relativeVDown_B81 :
    actualFirstRelativeVDown81 K (firstWireRelativeA81 K) = originalOldVB K :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem relativeVDown_ratio81 :
    actualFirstRelativeVDown81 K (firstWireRelativeRatio81 K) = originalOldVU K := by
  change actualFirstRelativeVDown81 K (MvPolynomial.X (some OldUParam.v)) = originalOldVU K
  exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (firstVBase_read_U K)

theorem originalActualFirstWireRelativeULift_reads81 :
    (actualFirstRelativeUDown81 K).comp (actualFirstWireRelativeULift81 K) = firstURawToChart K := by
  have hb (a : OldUBase K) : actualFirstRelativeUDown81 K (firstWireRelativeBase81 K a) =
      oldUCoeff K a := DFunLike.congr_fun (relativeUDown_base81 K) a
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,relativeWireU_C81,firstURawToChart_C,hb]
  · intro j
    cases j
    · change actualFirstRelativeUDown81 K (actualFirstWireRelativeULift81 K (firstUProdX K)) = firstURawToChart K (firstUProdX K)
      rw [relativeWireU_X81,firstURawToChart_X,map_add,relativeUDown_A81,hb]
    · change actualFirstRelativeUDown81 K (actualFirstWireRelativeULift81 K (firstUProdY K)) = firstURawToChart K (firstUProdY K)
      rw [relativeWireU_Y81,firstURawToChart_Y,map_add,map_mul,relativeUDown_ratio81,relativeUDown_A81,hb]

theorem originalActualFirstWireRelativeVLift_reads81 :
    (actualFirstRelativeVDown81 K).comp (actualFirstWireRelativeVLift81 K) = firstVRawToOldV K := by
  have hb (a : OldUBase K) : actualFirstRelativeVDown81 K (firstWireRelativeBase81 K a) =
      firstVBaseToOldV K a := DFunLike.congr_fun (relativeVDown_base81 K) a
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,relativeWireV_C81,firstVRawToOldV_C,hb]
  · intro j
    cases j
    · change actualFirstRelativeVDown81 K (actualFirstWireRelativeVLift81 K (firstUProdX K)) = firstVRawToOldV K (firstUProdX K)
      rw [relativeWireV_X81,firstVRawToOldV_X,map_add,map_mul,relativeVDown_ratio81,relativeVDown_B81,hb]
    · change actualFirstRelativeVDown81 K (actualFirstWireRelativeVLift81 K (firstUProdY K)) = firstVRawToOldV K (firstUProdY K)
      rw [relativeWireV_Y81,firstVRawToOldV_Y,map_add,relativeVDown_B81,hb]

theorem relativeBase_derivA81 (a : OldUBase K) :
    partial81 none (firstWireRelativeBase81 K a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C b => simp [firstWireRelativeBase81,partial_C]
  | add f g hf hg => simp only [map_add,hf,hg,add_zero]
  | mul_X f j hf =>
    simp only [map_mul,partial_mul,hf,zero_mul,zero_add]
    have h : firstWireRelativeBase81 K (MvPolynomial.X j) = MvPolynomial.X (some j) := by
      simp [firstWireRelativeBase81]
    rw [h,partial_X_of_ne (by simp : (some j : Option OldUParam) ≠ none),mul_zero]

private theorem relativeRoot_derivRatio81 (j : Fin 5) :
    partial81 (some OldUParam.v) (firstWireRelativeBase81 K (oldURoot K j)) = 0 := by
  simp [firstWireRelativeBase81,oldURoot,partial_X_of_ne]

private theorem relativeZ_derivRatio81 :
    partial81 (some OldUParam.v) (firstWireRelativeBase81 K (oldUZ K)) = 0 := by
  simp [firstWireRelativeBase81,oldUZ,partial_X_of_ne]

private theorem relativeRootProduct_derivRatio81 (A : Finset (Fin 5)) :
    partial81 (some OldUParam.v)
      (firstWireRelativeBase81 K (∏ j ∈ A, oldURoot K j)) = 0 := by
  induction A using Finset.induction_on with
  | empty => simp [partial_one]
  | @insert j A hj ih =>
    rw [Finset.prod_insert hj,map_mul,partial_mul,relativeRoot_derivRatio81,ih]
    simp

private theorem relativeSigma_derivRatio81 (n : ℕ) :
    partial81 (some OldUParam.v)
      (firstWireRelativeBase81 K (oldUSigma K n)) = 0 := by
  rw [oldUSigma,map_sum,map_sum]
  exact Finset.sum_eq_zero (fun A _ => relativeRootProduct_derivRatio81 K A)

private theorem relativeP_derivRatio81 :
    partial81 (some OldUParam.v) (firstWireRelativeBase81 K (oldUP K)) = 0 := by
  unfold oldUP
  simp only [map_add,map_sub,map_mul,pow_two,partial_mul,
    relativeZ_derivRatio81,relativeSigma_derivRatio81,mul_zero,zero_mul,sub_zero,add_zero]

private theorem relativeS_derivRatio81 :
    partial81 (some OldUParam.v) (firstWireRelativeBase81 K (oldUS K)) = 0 := by
  unfold oldUS
  simp only [map_sub,map_mul,partial_mul,relativeZ_derivRatio81,
    relativeSigma_derivRatio81,zero_mul,mul_zero,zero_add,sub_self]

def firstWireRelativeJacMinor81 (f g : FirstWireRelativePoly81 K) : FirstWireRelativePoly81 K :=
  partial81 none f * partial81 (some OldUParam.v) g -
    partial81 (some OldUParam.v) f * partial81 none g

theorem originalActualFirstWireRelativeUJacobian81 :
    firstWireRelativeJacMinor81 K
      (actualFirstWireRelativeULift81 K (firstUProdX K))
      (actualFirstWireRelativeULift81 K (firstUProdY K)) = firstWireRelativeA81 K := by
  rw [relativeWireU_X81,relativeWireU_Y81]
  simp only [firstWireRelativeJacMinor81,map_add,partial_mul,
    relativeBase_derivA81,relativeP_derivRatio81,relativeS_derivRatio81,
    firstWireRelativeA81,firstWireRelativeRatio81,partial_X_self,
    partial_X_of_ne (by simp : (some OldUParam.v : Option OldUParam) ≠ none),
    partial_X_of_ne (by simp : (none : Option OldUParam) ≠ some OldUParam.v)]
  ring

theorem originalActualFirstWireRelativeVJacobian81 :
    firstWireRelativeJacMinor81 K
      (actualFirstWireRelativeVLift81 K (firstUProdX K))
      (actualFirstWireRelativeVLift81 K (firstUProdY K)) = -firstWireRelativeA81 K := by
  rw [relativeWireV_X81,relativeWireV_Y81]
  simp only [firstWireRelativeJacMinor81,map_add,partial_mul,
    relativeBase_derivA81,relativeP_derivRatio81,relativeS_derivRatio81,
    firstWireRelativeA81,firstWireRelativeRatio81,partial_X_self,
    partial_X_of_ne (by simp : (some OldUParam.v : Option OldUParam) ≠ none),
    partial_X_of_ne (by simp : (none : Option OldUParam) ≠ some OldUParam.v)]
  ring

#print axioms actualFirstRelativeVDown81
#print axioms relativeBase_derivA81
#print axioms relativeVDown_base81
#print axioms relativeVDown_B81
#print axioms originalActualFirstWireRelativeUFactor81
#print axioms originalActualFirstWireRelativeVFactor81
#print axioms originalActualFirstWireRelativeULift_reads81
#print axioms originalActualFirstWireRelativeVLift_reads81
#print axioms originalActualFirstWireRelativeUJacobian81
#print axioms originalActualFirstWireRelativeVJacobian81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
