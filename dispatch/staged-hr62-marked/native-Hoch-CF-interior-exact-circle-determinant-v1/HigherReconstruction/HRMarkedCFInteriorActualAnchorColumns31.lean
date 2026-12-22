import HigherReconstruction.HRMarkedCFInteriorRelativeRow31

/-! In the published first-edge circle chart, the same original anchor
row reads the circle speed, and fixed-axis tangents have zero anchor
entry. The nonanchor rows use the very same original edges. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℕ} {i j : Vertices r}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cfInteriorPickedAnchorRow31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (v : Vertices r → K × K) (u : CFInteriorCircle31 K) (ω : K) (a : Axes r)
    (src : E.src a = i) (dst : E.dst a = j) (vi : v i = 0) (vj : v j = 0) :
    cfInteriorMovingRow31 E X v u ω a = ω := by
  unfold cfInteriorMovingRow31
  rw [src,dst,X.atOrigin,X.atOne,vi,vj,sub_zero,sub_zero]
  exact cfInterior_firstAngle31 u.val ω u.property

theorem cfInteriorPureCircleColumn31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (u : CFInteriorCircle31 K) (a e : Axes r) (src : E.src a = i) (dst : E.dst a = j) :
    cfInteriorMovingRow31 E X (fun _ => 0) u 1 e = 1 := by
  have h := cfInteriorRelativeActualRow31 E X (fun _ => 0) u (1:K) a e src dst rfl rfl
  rw [cfInteriorPickedAnchorRow31 E X (fun _ => 0) u (1:K) a src dst rfl rfl] at h
  exact sub_eq_zero.mp (by simpa [dArg] using h)

theorem cfInteriorFixedAxisColumn31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (v : Vertices r → K × K) (u : CFInteriorCircle31 K) (a e : Axes r)
    (src : E.src a = i) (dst : E.dst a = j) (vi : v i = 0) (vj : v j = 0) :
    cfInteriorMovingRow31 E X v u 0 e =
      dArg (X.points.val (E.dst e) - X.points.val (E.src e)) (v (E.dst e) - v (E.src e)) := by
  have h := cfInteriorRelativeActualRow31 E X v u 0 a e src dst vi vj
  rw [cfInteriorPickedAnchorRow31 E X v u 0 a src dst vi vj,sub_zero] at h
  exact h

#print axioms cfInteriorPickedAnchorRow31
#print axioms cfInteriorPureCircleColumn31
#print axioms cfInteriorFixedAxisColumn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
