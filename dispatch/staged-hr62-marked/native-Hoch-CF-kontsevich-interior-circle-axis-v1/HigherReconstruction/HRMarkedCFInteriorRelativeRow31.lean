import HigherReconstruction.HRMarkedCFInteriorCircleAxis31
import HigherReconstruction.HRMarkedCFOriginalNoPole31

/-! Relative interior angle row in precisely the same edge-anchored
circle trivialization as Kontsevich §6.6. The chosen source and target
are literal labels of E; no independent chart or graph is substituted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℕ} {i j : Vertices r}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

def cfInteriorMovingRow31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (v : Vertices r → K × K) (u : CFInteriorCircle31 K) (ω : K) (e : Axes r) : K :=
  let p := X.points.val (E.dst e) - X.points.val (E.src e)
  let h := v (E.dst e) - v (E.src e)
  dArg (cfRotate31 u.val p) (cfRotate31 u.val h + ω • cfQuarterTurn31 (cfRotate31 u.val p))

theorem cfInteriorRelativeActualRow31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (v : Vertices r → K × K) (u : CFInteriorCircle31 K) (ω : K) (a e : Axes r)
    (src : E.src a = i) (dst : E.dst a = j) (vi : v i = 0) (vj : v j = 0) :
    cfInteriorMovingRow31 E X v u ω e - cfInteriorMovingRow31 E X v u ω a =
      dArg (X.points.val (E.dst e) - X.points.val (E.src e)) (v (E.dst e) - v (E.src e)) := by
  have n : X.points.val (E.dst e) - X.points.val (E.src e) ≠ 0 := by
    intro h
    exact E.proper e (X.points.property (sub_eq_zero.mp h)).symm
  have h0 := ne_of_gt (cfRadius_pos_of_ne31 _ n)
  unfold cfInteriorMovingRow31
  rw [src,dst,X.atOrigin,X.atOne,vi,vj,sub_zero,sub_zero]
  exact cfInterior_suppress_firstAngle31 u.val _ _ ω u.property h0

#print axioms cfInteriorRelativeActualRow31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
