import HigherReconstruction.DiagonalSection31CFOriginalA5FactorVolumeFubini31
import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! The one original aerial-ground factor appearing on both nonzero
faces of C⁺₁,₂. In the actual A.8 chart the only coordinate is its
ground slot. In the products below the other factor is the original
ordered two-ground point, always with mass one. The positive and
negative signs are the outward signs of the two native faces; this
module does not construct their compact charts or invoke Stokes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open MeasureTheory
attribute [local instance] cf31OriginalFactorMeasurableSpace31

def cf31COneTwoFactorSlot31 : Slot 0 1 := .inr 0

private theorem cf31COneTwoFactorSlot_unique31 (e : Slot 0 1) :
    e = cf31COneTwoFactorSlot31 := by
  cases e with
  | inl p => exact Fin.elim0 p.1
  | inr j =>
    have h : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact congrArg Sum.inr h

def cf31COneTwoOneEdgeGraph31 : Graph 0 1 where
  src := fun _ => 0
  dst := fun _ => .inr 0
  proper := by
    intro _ h
    cases h
  simple := fun i j _ =>
    (cf31COneTwoFactorSlot_unique31 i).trans (cf31COneTwoFactorSlot_unique31 j).symm

def cf31COneTwoOneEdgeFactor31 : Factor 1 1 :=
  Factor.graph cf31COneTwoOneEdgeGraph31

/-- The sole surviving ordered arc reads the same ground slot after
either labelled contraction. This relates the phase before taking
a derivative or integrating. -/
theorem cf31COneTwoOneEdgeFactor_phase31 (x : OpenChart ℝ 0 1) :
    cf31PrintedEdgePhase cf31COneTwoOneEdgeGraph31 x.val cf31COneTwoFactorSlot31 =
      cf31HarmonicPairPhase (0,1) (x.val (.inr 0),0) := rfl

/-- The actual determinant is of size one. No arity projection or
change of coefficient is needed to read its raw angular form. -/
theorem cf31COneTwoOneEdgeFactor_density31 (x : OpenChart ℝ 0 1) :
    cf31COneTwoOneEdgeFactor31.density x = 2/(1+(x.val (.inr 0))^2) := by
  let e : Slot 0 1 := cf31COneTwoFactorSlot31
  let c : ℝ := x.val e
  have hcard : Fintype.card (Slot 0 1) = 1 :=
    (HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.dimension 0 1).trans rfl
  change (cf31COneTwoOneEdgeGraph31.rows x.val : Matrix (Slot 0 1) (Slot 0 1) ℝ).det = _
  rw [Matrix.det_eq_elem_of_card_eq_one hcard e]
  change form x.val (Pi.single e (1:ℝ)) 0 (.inr 0) = 2/(1+c^2)
  have h₁ : (Pi.single e (1:ℝ) : Chart ℝ 0 1) e = (1:ℝ) := by
    simp only [Pi.single_eq_same]
  unfold form
  change dArg (((c,0):ℝ × ℝ)-(0,1))
      ((((Pi.single e (1:ℝ) : Chart ℝ 0 1) e,0):ℝ × ℝ)-(0,0)) -
    dArg (((c,0):ℝ × ℝ)-bar ((0,1):ℝ × ℝ))
      ((((Pi.single e (1:ℝ) : Chart ℝ 0 1) e,0):ℝ × ℝ)-bar ((0,0):ℝ × ℝ)) = _
  have ed : ((c,0)-(0,1) : ℝ × ℝ) = (c,-1) := by
    apply Prod.ext
    · exact sub_zero _
    · exact zero_sub _
  have er : ((c,0)-bar (0,1) : ℝ × ℝ) = (c,1) := by
    apply Prod.ext
    · exact sub_zero _
    · change (0:ℝ)-(-1)=1
      ring
  have et : bar ((0,0) : ℝ × ℝ) = (0,0) := Prod.ext rfl neg_zero
  have ev : ((1,0)-(0,0) : ℝ × ℝ) = (1,0) := by
    apply Prod.ext
    · exact sub_zero _
    · exact sub_zero _
  rw [h₁,ed,er,et,ev]
  change (c*0-(-1)*1)/(c*c+(-1)*(-1)) -
    (c*0-1*1)/(c*c+1*1) = 2/(1+c^2)
  have eD : c*c+(-1)*(-1)=1+c^2 := by ring
  have eR : c*c+1*1=1+c^2 := by ring
  rw [eD,eR,← sub_div]
  exact congrArg (fun z : ℝ => z / (1+c^2)) (by ring : c*0-(-1)*1-(c*0-1*1)=2)

def cf31COneTwoOneEdgeNormalized31 (x : cf31COneTwoOneEdgeFactor31.X (K:=ℝ)) : ℝ :=
  cf31COneTwoOneEdgeFactor31.density x / (2*Real.pi)

theorem cf31COneTwoOneEdgeFactor_pairIntegration31 :
    (∫ p, (1:ℝ)*cf31COneTwoOneEdgeNormalized31 p.2
      ∂((cf31OriginalFactorVolume31 Factor.ground).prod
        (cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31))) -
    (∫ p, cf31COneTwoOneEdgeNormalized31 p.1*(1:ℝ)
      ∂((cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31).prod
        (cf31OriginalFactorVolume31 Factor.ground))) = 0 := by
  have h₀ := cf31OriginalFactorVolume_fubini31 Factor.ground cf31COneTwoOneEdgeFactor31
    (fun _ => (1:ℝ)) cf31COneTwoOneEdgeNormalized31
  have h₁ := cf31OriginalFactorVolume_fubini31 cf31COneTwoOneEdgeFactor31 Factor.ground
    cf31COneTwoOneEdgeNormalized31 (fun _ => (1:ℝ))
  have e₀ : Factor.ground.integral actualRealAnalytic31 (fun _ => (1:ℝ)) = 1 := rfl
  have e := congrArg₂ (fun x y : ℝ => x-y) h₀ h₁
  refine e.trans ?_
  let v : ℝ := cf31COneTwoOneEdgeFactor31.integral actualRealAnalytic31 cf31COneTwoOneEdgeNormalized31
  change (Factor.ground.integral actualRealAnalytic31 (fun _ => (1:ℝ))) * v -
    v * (Factor.ground.integral actualRealAnalytic31 (fun _ => (1:ℝ))) = 0
  rw [e₀,one_mul,mul_one,sub_self]

#print axioms cf31COneTwoOneEdgeFactor_phase31
#print axioms cf31COneTwoOneEdgeFactor_density31
#print axioms cf31COneTwoOneEdgeFactor_pairIntegration31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
