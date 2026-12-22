import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! Scalar compatibility for the actual literal cokernel readback,
over the original algebra map, before taking H⁰. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem onLiteralClosedCoker_smul31 (a : k)
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    onLiteralClosedCoker31 s (a • x) =
      (algebraMap k R a) • onLiteralClosedCoker31 s x := by
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective y
  change
    (LinearMap.range T.down.d₁).mkQ
      (Z2.literalZeroBlock31 (algebraMap k (P k I)) (a • x).val 0 z) =
    s.act (U:=T.down.cok) (algebraMap k R a)
      ((LinearMap.range T.down.d₁).mkQ (Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 z))
  rw [← s.π.commutes a,s.act_eq T.down.killed,← map_smul]
  apply congrArg ((LinearMap.range T.down.d₁).mkQ)
  apply Subtype.ext
  change ((algebraMap k (P k I) a) • Z2.raw (algebraMap k (P k I)) x.val).mulVec z.val =
    (algebraMap k (P k I) a) • (Z2.raw (algebraMap k (P k I)) x.val).mulVec z.val
  rw [Matrix.smul_mulVec]

#print axioms onLiteralClosedCoker_smul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
