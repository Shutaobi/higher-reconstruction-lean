import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialEscapingCodimTangent31
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The actual A.5 codimension wedge on this original all-aerial S₂
face vanishes when an arc exits to the only exterior ground. The
matrix is indexed by the frozen enumeration of the original G.arcs
and any same-dimensional tangential frame, so the zero column is not
a convention about chart orientation or a prescribed order. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialNativeFaceArcMatrix31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin G.arcs.card → CF31A5InnerAmbient31 F) :
    Matrix (Fin G.arcs.card) (Fin G.arcs.card) ℝ :=
  Matrix.of fun s t =>
    let Θ := cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll (edges t)
    cf31CircleForm (Θ (x.val,(0:ℝ))) (fderiv ℝ Θ (x.val,(0:ℝ)) (v s,(0:ℝ))) /
      (2 * Real.pi)

theorem cf31A5AllAerialNativeFaceWedge_escapeZero31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin G.arcs.card → CF31A5InnerAmbient31 F)
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val) :
    (cf31A5AllAerialNativeFaceArcMatrix31 F h ha y hAll x edges v).det = 0 := by
  let M := cf31A5AllAerialNativeFaceArcMatrix31 F h ha y hAll x edges v
  let c := edges.symm e
  have hcol (s : Fin G.arcs.card) : M s c = 0 := by
    change cf31CircleForm
      (cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll (edges c) (x.val,(0:ℝ)))
      (fderiv ℝ (cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll (edges c))
        (x.val,(0:ℝ)) (v s,(0:ℝ))) / (2 * Real.pi) = 0
    rw [show edges c = e from edges.apply_symm_apply e]
    exact cf31A5AllAerialEscapingCodimCircle_zero31 F h ha y hAll e j he x (v s)
  exact Matrix.det_eq_zero_of_column_eq_zero c hcol

#print axioms cf31A5AllAerialNativeFaceWedge_escapeZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
