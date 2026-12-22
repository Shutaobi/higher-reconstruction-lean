import HigherReconstruction.HRMarkedCFInteriorNormalSpecialization31
import HigherReconstruction.HRMarkedCFInteriorRelativeRow31

/-! In the same chosen-edge circle chart, the literal normal
specialization is the source of the already verified relative angular
row. We do not assert a compactification, Fubini, or Stokes theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000

def cfInteriorLiteralNormalFull31 (E : Edges r) (X v : Vertices r → K × K)
    (c dc : K × K) (s ds : K) (e : Axes r) : K :=
  cfInteriorNormalDirect31 c dc (X (E.src e)) (X (E.dst e)) (v (E.src e)) (v (E.dst e)) s ds -
  cfInteriorNormalReflected31 c dc (X (E.src e)) (X (E.dst e)) (v (E.src e)) (v (E.dst e)) s ds

def cfInteriorLiteralNormalRegularized31 (E : Edges r) (X v : Vertices r → K × K)
    (c dc : K × K) (s ds : K) (e : Axes r) : K :=
  dArg (X (E.dst e) - X (E.src e)) (v (E.dst e) - v (E.src e)) -
  cfInteriorNormalReflected31 c dc (X (E.src e)) (X (E.dst e)) (v (E.src e)) (v (E.dst e)) s ds

theorem cfInteriorLiteralNormal_offFace31 (E : Edges r) (X v : Vertices r → K × K)
    (c dc : K × K) (s ds : K) (e : Axes r) (hs : s ≠ 0) :
    cfInteriorLiteralNormalFull31 E X v c dc s ds e =
      cfInteriorLiteralNormalRegularized31 E X v c dc s ds e := by
  unfold cfInteriorLiteralNormalFull31 cfInteriorLiteralNormalRegularized31
  rw [cfInteriorNormalDirect_exact31 _ _ _ _ _ _ s ds hs]

theorem cfInteriorLiteralNormal_tangentFace31 (E : Edges r) (X v : Vertices r → K × K)
    (c dc : K × K) (e : Axes r) :
    cfInteriorLiteralNormalRegularized31 E X v c dc 0 0 e =
      dArg (X (E.dst e) - X (E.src e)) (v (E.dst e) - v (E.src e)) := by
  rw [cfInteriorLiteralNormalRegularized31,cfInteriorNormalReflected_face31,sub_zero]

theorem cfInteriorLiteralNormalFace_eq_relative31 [LinearOrder K] [IsStrictOrderedRing K]
    {i j : Vertices r} (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (v : Vertices r → K × K) (u : CFInteriorCircle31 K) (ω : K)
    (c dc : K × K) (a e : Axes r) (src : E.src a = i) (dst : E.dst a = j)
    (vi : v i = 0) (vj : v j = 0) :
    cfInteriorLiteralNormalRegularized31 E X.points.val v c dc 0 0 e =
      cfInteriorMovingRow31 E X v u ω e - cfInteriorMovingRow31 E X v u ω a :=
  (cfInteriorLiteralNormal_tangentFace31 E X.points.val v c dc e).trans
    (cfInteriorRelativeActualRow31 E X v u ω a e src dst vi vj).symm

#print axioms cfInteriorLiteralNormal_offFace31
#print axioms cfInteriorLiteralNormal_tangentFace31
#print axioms cfInteriorLiteralNormalFace_eq_relative31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
