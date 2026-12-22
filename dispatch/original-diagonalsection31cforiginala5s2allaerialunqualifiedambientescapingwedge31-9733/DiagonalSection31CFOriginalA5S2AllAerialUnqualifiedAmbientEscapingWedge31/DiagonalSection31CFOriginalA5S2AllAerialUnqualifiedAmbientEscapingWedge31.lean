import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedAmbientEscapingPhase31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEscapingTangent31
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The actual all-retained C² phase gives a zero tangent row at
an escaping edge on the no-Clean original two-ground S₂ collar.
The signed ambient germ identifies the true derivatives, not
only values on the zero-normal slice. Thus the frozen-ordered
codimension wedge has a genuine zero column on this face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Filter Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialUnqualifiedAmbientEscapingFDeriv_zero31
    (hTwo : m-F.grounds.card+1 = 2) (e : ↥G.arcs)
    (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (v : CF31A5InnerAmbient31 F) :
    fderiv ℝ (cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll e)
      (x.val,(0:ℝ)) (v,(0:ℝ)) = (0 : ℝ × ℝ) := by
  let O := cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll
  let P := cf31A5OriginalUnqualifiedPairOpen31 F ha hAll e
  let A := cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll e
  let B := cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e
  let z : CF31A5PositiveAmbient31 F := (x.val,0)
  have hzO : z ∈ O := cf31A5AllAerialUnqualifiedCommonOpen_zero31 F ha hAll hTwo x
  have hzP : z ∈ P := (cf31A5OriginalUnqualifiedEscapingPhase_zero31 F ha hAll hTwo e j he x.val).1
  have hnO : O ∈ 𝓝 z := (cf31A5AllAerialUnqualifiedCommonOpen_isOpen31 F ha hAll).mem_nhds hzO
  have hnP : P ∈ 𝓝 z := (cf31A5OriginalUnqualifiedPairOpen_isOpen31 F ha hAll e).mem_nhds hzP
  have hAB : A =ᶠ[𝓝 z] B := by
    filter_upwards [hnO,hnP] with u hO hP
    exact cf31A5AllAerialUnqualifiedAmbientEscapingPhase_read31 F ha hAll e j he ⟨u,hO⟩ hP
  have hA : DifferentiableAt ℝ A z :=
    ((cf31A5AllAerialUnqualifiedAmbientCodimPhase_contDiffOn31 (k:=1) F ha hAll e).contDiffAt
      hnO).differentiableAt le_rfl
  have hB : DifferentiableAt ℝ B z :=
    ((cf31A5OriginalUnqualifiedEscapingPhase_contDiffOn31 (k:=1) F ha hAll e).contDiffAt
      hnP).differentiableAt le_rfl
  have hL : fderiv ℝ A z = fderiv ℝ B z :=
    hA.hasFDerivAt.unique (hB.hasFDerivAt.congr_of_eventuallyEq hAB)
  change fderiv ℝ A z (v,(0:ℝ)) = _
  rw [hL]
  exact cf31A5OriginalUnqualifiedEscapingFDeriv_zero31 F ha hAll hTwo e j he x.val v

theorem cf31A5AllAerialUnqualifiedAmbientEscapingCircle_zero31
    (hTwo : m-F.grounds.card+1 = 2) (e : ↥G.arcs)
    (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (v : CF31A5InnerAmbient31 F) :
    let Θ := cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll e
    cf31CircleForm (Θ (x.val,(0:ℝ))) (fderiv ℝ Θ (x.val,(0:ℝ)) (v,(0:ℝ))) /
      (2 * Real.pi) = 0 := by
  intro Θ
  rw [show fderiv ℝ Θ (x.val,(0:ℝ)) (v,(0:ℝ)) = (0 : ℝ × ℝ) from
    cf31A5AllAerialUnqualifiedAmbientEscapingFDeriv_zero31 F ha hAll hTwo e j he x v]
  change (_*(0:ℝ)-_*0)/(2*Real.pi) = 0
  rw [mul_zero,mul_zero,sub_self,zero_div]

def cf31A5AllAerialUnqualifiedNativeFaceArcMatrix31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin G.arcs.card → CF31A5InnerAmbient31 F) :
    Matrix (Fin G.arcs.card) (Fin G.arcs.card) ℝ :=
  Matrix.of fun s t =>
    let Θ := cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll (edges t)
    cf31CircleForm (Θ (x.val,(0:ℝ))) (fderiv ℝ Θ (x.val,(0:ℝ)) (v s,(0:ℝ))) /
      (2 * Real.pi)

theorem cf31A5AllAerialUnqualifiedNativeFaceWedge_escapeZero31
    (hTwo : m-F.grounds.card+1 = 2)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin G.arcs.card → CF31A5InnerAmbient31 F)
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val) :
    (cf31A5AllAerialUnqualifiedNativeFaceArcMatrix31 F ha hAll x edges v).det = 0 := by
  let M := cf31A5AllAerialUnqualifiedNativeFaceArcMatrix31 F ha hAll x edges v
  let c := edges.symm e
  have hcol (s : Fin G.arcs.card) : M s c = 0 := by
    change cf31CircleForm
      (cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll (edges c) (x.val,(0:ℝ)))
      (fderiv ℝ (cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll (edges c))
        (x.val,(0:ℝ)) (v s,(0:ℝ))) / (2 * Real.pi) = 0
    rw [show edges c = e from edges.apply_symm_apply e]
    exact cf31A5AllAerialUnqualifiedAmbientEscapingCircle_zero31 F ha hAll hTwo e j he x (v s)
  exact Matrix.det_eq_zero_of_column_eq_zero c hcol

#print axioms cf31A5AllAerialUnqualifiedAmbientEscapingFDeriv_zero31
#print axioms cf31A5AllAerialUnqualifiedAmbientEscapingCircle_zero31
#print axioms cf31A5AllAerialUnqualifiedNativeFaceWedge_escapeZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
