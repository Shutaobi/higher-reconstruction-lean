import HigherReconstruction.DiagonalWalkNativeStructureOuterBrace31
import HigherReconstruction.DiagonalWalkNativeStructureInnerScan31

/-! The actual multilinear native differential is exactly the negative
commutator with the actual suspended dg structure.  This is the precise
cochain convention needed to apply the ordinary brace dg Lie theorem. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y : S} {p n : ℤ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

theorem rawDiffNativeComm31 (f : RawTerms31 L (p+1)) (hf : Multilinear (rawCoeff31 f))
    (w : Walk L x y) (h : w.deg+((p+1)+1)=n) :
    rawCoeff31 (rawDiff31 L (p+1) f) w h =
      -commutator (nativeStructure31 L) (rawCoeff31 f) w (by omega) := by
  let F := rawCoeff31 f
  have e : w.deg+(p+1)+1=n := by omega
  let D := nativeOuterOutput31 F w e
  let A := front F w e
  let I := brace F (nativeStructure31 L) w (by omega : w.deg+(p+1+1)=n)
  let R := scanLast31 F (.nil y) w (by rw [deg_nil];omega)
  have hD : D=(e ▸ (L.hom x y).d (w.deg+(p+1)) (F w rfl)) :=
    rawDiffTransportLM31_apply (L.hom x y) e _
  have hS : scan F (.nil y) w (by rw [deg_nil];omega)=twist (p+1) I+R :=
    scanNativeBrace31 hf w e
  have hR : rhs F w e = A+(twist (p+1) I+R) := congrArg (A+·) hS
  have hO : brace (nativeStructure31 L) F w (by omega : w.deg+(1+p+1)=n) =
      -D+A+R := braceNativeOuter31 F w (by omega)
  calc
    _ = rawDiffAt31 w e f := rawDiff31_at w h f
    _ = (e ▸ (L.hom x y).d (w.deg+(p+1)) (F w rfl))-rhs F w e := rawDiffAt31_apply w e f
    _ = D-(A+(twist (p+1) I+R)) := congrArg₂ (·-·) hD.symm hR
    _ = -((-D+A+R)-twist p I) := by rw [twist_succ];abel
    _ = _ := by rw [commutator,one_mul,hO]

#print axioms rawDiffNativeComm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
