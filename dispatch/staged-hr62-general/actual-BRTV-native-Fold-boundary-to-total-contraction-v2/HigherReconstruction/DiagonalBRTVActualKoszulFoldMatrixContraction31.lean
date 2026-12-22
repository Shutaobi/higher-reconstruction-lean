import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedCoords31
import HigherReconstruction.DiagonalBRTVFoldContractionTransport31

/-! On the same framed Fold, matrix anticommutation is equivalent to a
total contraction. This direction retains the specific matrix witness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
open scoped Classical
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

private theorem foldMatrixLin_contract31 {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
    (D H : Matrix J J R) (h : D*H+H*D = 1) :
    (Matrix.toLin' D : Module.End R (J → R)) * Matrix.toLin' H +
      (Matrix.toLin' H : Module.End R (J → R)) * Matrix.toLin' D = 1 := by
  have h' := congrArg (fun x : Matrix J J R => (Matrix.toLin' x : Module.End R (J → R))) h
  change Matrix.toLin' (D*H+H*D) = Matrix.toLin' (1 : Matrix J J R) at h'
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul] at h'
  exact h'.trans (LinearMap.ext fun x => Matrix.one_mulVec x)

theorem foldFramedCoords_curvedSymm31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    (foldFramedCoords31 A hA).symm.toLinearMap.comp (Matrix.toLin' (foldFramedFactor31 A hA).D) =
      (foldTotalCurved31 A).comp (foldFramedCoords31 A hA).symm.toLinearMap := by
  let e := foldFramedCoords31 A hA
  let D' : Module.End (P k I) ((foldFramedFactor31 A hA).size.idx → P k I) :=
    Matrix.toLin' (foldFramedFactor31 A hA).D
  apply LinearMap.ext
  intro x
  apply e.injective
  have he := LinearMap.congr_fun (foldFramedCoords_curved31 A hA) (e.symm x)
  change e (foldTotalCurved31 A (e.symm x)) = D' (e (e.symm x)) at he
  rw [e.apply_symm_apply] at he
  change e (e.symm (D' x)) = e (foldTotalCurved31 A (e.symm x))
  exact (e.apply_symm_apply _).trans he.symm

theorem foldFramedCoords_totalContraction31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (H : Matrix ((foldFramedFactor31 A hA).size.idx) ((foldFramedFactor31 A hA).size.idx) (P k I))
    (h : (foldFramedFactor31 A hA).D * H + H * (foldFramedFactor31 A hA).D = 1) :
    foldTotalCurved31 A * foldTransportContraction31 (foldFramedCoords31 A hA).symm (Matrix.toLin' H) +
      foldTransportContraction31 (foldFramedCoords31 A hA).symm (Matrix.toLin' H) * foldTotalCurved31 A = 1 :=
  foldTransportContraction_eq31 (foldFramedCoords31 A hA).symm
    (Matrix.toLin' (foldFramedFactor31 A hA).D) (foldTotalCurved31 A)
    (foldFramedCoords_curvedSymm31 A hA) (Matrix.toLin' H) (foldMatrixLin_contract31 _ _ h)

#print axioms foldFramedCoords_curvedSymm31
#print axioms foldFramedCoords_totalContraction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
