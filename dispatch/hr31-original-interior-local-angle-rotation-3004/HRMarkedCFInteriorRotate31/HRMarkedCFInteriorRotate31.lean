import HigherReconstruction.HRMarkedCFOriginalEdgeJet31
import HigherReconstruction.DiagonalAngularFaceInterior

/-! Kontsevich §6.6 interior chart, with actual angular derivative.
Unit planar rotation preserves the literal dArg row; a moving angle
adds exactly its common circle velocity before subtraction of the
same distinguished edge row. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def cfRotate31 (u x : K × K) : K × K :=
  (u.1*x.1-u.2*x.2,u.2*x.1+u.1*x.2)

def cfQuarterTurn31 (x : K × K) : K × K := (-x.2,x.1)

theorem cfRotate_radius31 (u x : K × K) :
    radius (cfRotate31 u x) = radius u * radius x := by
  simp only [radius,cfRotate31]
  ring

theorem cfRotate_area31 (u x h : K × K) :
    cfArgArea31 (cfRotate31 u x) (cfRotate31 u h) = radius u * cfArgArea31 x h := by
  simp only [cfArgArea31,cfRotate31,radius]
  ring

theorem cfRotate_inverse31 (u x : K × K) (hu : radius u = 1) :
    cfRotate31 (bar u) (cfRotate31 u x) = x := by
  apply Prod.ext
  · calc
      _ = radius u * x.1 := by simp only [cfRotate31,bar,radius]; ring
      _ = _ := by rw [hu,one_mul]
  · calc
      _ = radius u * x.2 := by simp only [cfRotate31,bar,radius]; ring
      _ = _ := by rw [hu,one_mul]

theorem cfDArg_rotate31 (u x h : K × K) (hu : radius u = 1) :
    dArg (cfRotate31 u x) (cfRotate31 u h) = dArg x h := by
  change cfArgArea31 (cfRotate31 u x) (cfRotate31 u h) / radius (cfRotate31 u x) =
    cfArgArea31 x h / radius x
  rw [cfRotate_area31,cfRotate_radius31,hu,one_mul,one_mul]

theorem cfArg_circleDrift31 (x h : K × K) (ω : K) (hx : radius x ≠ 0) :
    dArg x (h+ω • cfQuarterTurn31 x) = dArg x h + ω := by
  change cfArgArea31 x (h+ω • cfQuarterTurn31 x) / radius x =
    cfArgArea31 x h / radius x + ω
  have v : cfArgArea31 x (h+ω • cfQuarterTurn31 x) =
      cfArgArea31 x h + ω*radius x := by
    simp only [cfArgArea31,cfQuarterTurn31,radius,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [v,add_div,mul_div_cancel_right₀ _ hx]

theorem cfDArg_rotateMoving31 (u x h : K × K) (ω : K) (hu : radius u = 1) (hx : radius x ≠ 0) :
    dArg (cfRotate31 u x) (cfRotate31 u h + ω • cfQuarterTurn31 (cfRotate31 u x)) =
      dArg x h + ω := by
  have h₀ : radius (cfRotate31 u x) ≠ 0 := by rw [cfRotate_radius31,hu,one_mul]; exact hx
  rw [cfArg_circleDrift31 _ _ _ h₀,cfDArg_rotate31 u x h hu]

theorem cfInterior_firstAngle31 (u : K × K) (ω : K) (hu : radius u = 1) :
    dArg (cfRotate31 u (1,0)) (cfRotate31 u 0 + ω • cfQuarterTurn31 (cfRotate31 u (1,0))) = ω := by
  have h : radius ((1,0) : K × K) ≠ 0 := by simp [radius]
  rw [cfDArg_rotateMoving31 u _ _ ω hu h]
  simp [dArg]

theorem cfInterior_suppress_firstAngle31 (u x h : K × K) (ω : K)
    (hu : radius u = 1) (hx : radius x ≠ 0) :
    dArg (cfRotate31 u x) (cfRotate31 u h + ω • cfQuarterTurn31 (cfRotate31 u x)) -
      dArg (cfRotate31 u (1,0)) (cfRotate31 u 0 + ω • cfQuarterTurn31 (cfRotate31 u (1,0))) =
    dArg x h := by
  rw [cfDArg_rotateMoving31 u x h ω hu hx,cfInterior_firstAngle31 u ω hu,add_sub_cancel_right]

#print axioms cfRotate_inverse31
#print axioms cfDArg_rotateMoving31
#print axioms cfInterior_firstAngle31
#print axioms cfInterior_suppress_firstAngle31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
