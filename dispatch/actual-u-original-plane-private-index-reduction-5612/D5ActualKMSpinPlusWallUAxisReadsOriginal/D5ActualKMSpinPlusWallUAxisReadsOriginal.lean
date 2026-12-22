import D5ActualKMSpinPlusWallUPlaneRead
import D5ActualKMSpinPlusWallUSixthBase
import D5ActualWallUPlaneAxisMap

/-! The actual original U curve is the exact Z=-b₃² monic cut
of the specialized original two-coordinate plane, before
localization. The denominator is evaluated on that same cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallUAxisZ : ActualKMSpinPlusWallBase K :=
  -((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)))^2)

def actualKMSpinPlusWallUPlaneAxis :
    ActualKMSpinPlusWallUPlane K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  actualWallUPlaneAxisMap (actualKMSpinPlusWallUAxisZ K)

theorem actualKMSpinPlusWallUPlaneAxis_reads_original :
    (actualKMSpinPlusWallUPlaneAxis K).comp (actualKMSpinPlusWallUPlaneRead K) =
      actualKMSpinPlusWallUSixthBaseRead K := by
  let f := actualKMSpinPlusWallUPlaneAxis K
  let e := actualKMSpinPlusWallUPlaneRead K
  let g := actualKMSpinPlusWallUSixthBaseRead K
  apply MvPolynomial.ringHom_ext
  · intro k
    have h : oldUSixthBScalar K (MvPolynomial.C k) = MvPolynomial.C k := by
      change MvPolynomial.rename OldUParam.root (MvPolynomial.C k) = _
      rw [MvPolynomial.rename_C]
    have hc : e (MvPolynomial.C k) =
        MvPolynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.C k)) :=
      (congrArg e h).symm.trans (actualKMSpinPlusWallUPlaneRead_C K (MvPolynomial.C k))
    change f (e (MvPolynomial.C k)) = g (MvPolynomial.C k)
    rw [hc]
    exact (actualWallUPlaneAxisMap_C _ _).trans
      (show g (MvPolynomial.C k) = _ from MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro i
    cases i with
    | v =>
      change f (e (oldUV K)) = g (oldUV K)
      rw [actualKMSpinPlusWallUPlaneRead_u,actualKMSpinPlusWallUSixthBaseRead_u]
      exact actualWallUPlaneAxisMap_u _
    | z =>
      change f (e (oldUZ K)) = g (oldUZ K)
      rw [actualKMSpinPlusWallUPlaneRead_Z,actualKMSpinPlusWallUSixthBaseRead_Z]
      change actualWallUPlaneAxisMap (actualKMSpinPlusWallUAxisZ K) (MvPolynomial.X true) = _
      rw [actualWallUPlaneAxisMap_Z,actualKMSpinPlusWallUAxisZ,map_neg]
    | root j =>
      have h : oldUSixthBScalar K (MvPolynomial.X j) = oldURoot K j := by
        change MvPolynomial.rename OldUParam.root (MvPolynomial.X j) = MvPolynomial.X (OldUParam.root j)
        rw [MvPolynomial.rename_X]
      have hc : e (oldURoot K j) =
          MvPolynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.X j)) :=
        (congrArg e h).symm.trans (actualKMSpinPlusWallUPlaneRead_C K (MvPolynomial.X j))
      change f (e (oldURoot K j)) = g (oldURoot K j)
      rw [hc,actualKMSpinPlusWallUSixthBaseRead_root]
      exact actualWallUPlaneAxisMap_C _ _

theorem actualKMSpinPlusWallUAmbientD_reads_original :
    actualKMSpinPlusWallUPlaneAxis K (actualKMSpinPlusWallUAmbientD K) =
      actualKMSpinPlusWallUSixthDenom K :=
  RingHom.congr_fun (actualKMSpinPlusWallUPlaneAxis_reads_original K) (oldUPu K * oldUH K)

#print axioms actualKMSpinPlusWallUPlaneAxis_reads_original
#print axioms actualKMSpinPlusWallUAmbientD_reads_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
