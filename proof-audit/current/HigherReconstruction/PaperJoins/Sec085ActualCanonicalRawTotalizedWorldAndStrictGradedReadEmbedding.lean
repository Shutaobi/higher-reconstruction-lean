import HigherReconstruction.DiagonalBRTVActualOriginalPeriodicNativeTest31
import HigherReconstruction.DiagonalPeriodTable

/- The exact homogeneous-component projection on the raw direct-sum
native model. The old World and the directed comparison are constructed,
not arbitrary choices of quasi-equivalent enhancements. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower
universe u v
variable {k : Type u} [Field k] {O : Type v} (T : Table.{u,u,v} k O)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1800000

def actualNativeTableOldWorld85 : HigherReconstruction.Periodic.Cat.World.{u,v} k where
  O := O
  G := actualNativeTestPeriodicCat31 T
  enr := actualTableRawSumCatEnriched31 (actualTableHOnly31 T) (actualNativeTestHGradedDist31 T)
  B := actualNativeTestPeriodicDG31 T

private abbrev nativeOldGrade85 (X Y : O) (n : ℤ) :
    (T.hom X Y).X n ≃ₗ[k] ((actualNativeTableOldWorld85 T).enhancement.dg.hom X Y).X n :=
  actualTableRawSumGradeEquiv31 T X Y n

private theorem nativeOldGradeD85 (X Y : O) (n : ℤ) (x : (T.hom X Y).X n) :
    ((actualNativeTableOldWorld85 T).enhancement.dg.hom X Y).d n (nativeOldGrade85 T X Y n x) =
      nativeOldGrade85 T X Y (n+1) ((T.hom X Y).d n x) :=
  Subtype.ext (actualTableRawSumD_at31 T X Y n x)

private theorem nativeOldGradeMul85 {X Y Z : O} {i j n : ℤ} (e : i+j=n)
    (x : (T.hom Y Z).X i) (y : (T.hom X Y).X j) :
    (actualNativeTableOldWorld85 T).enhancement.dg.m e
      (nativeOldGrade85 T Y Z i x) (nativeOldGrade85 T X Y j y) =
        nativeOldGrade85 T X Z n (T.m e x y) :=
  Subtype.ext (actualTableRawSumMul_at_to31 T e x y)

private def nativeOldGradeRead85 (X Y : O) :
    Chain ((actualNativeTableOldWorld85 T).enhancement.dg.hom X Y) (T.hom X Y) where
  app n := (nativeOldGrade85 T X Y n).symm.toLinearMap
  comm n x := by
    obtain ⟨a,rfl⟩ := (nativeOldGrade85 T X Y n).surjective x
    change (T.hom X Y).d n ((nativeOldGrade85 T X Y n).symm (nativeOldGrade85 T X Y n a)) =
      (nativeOldGrade85 T X Y (n+1)).symm
        (((actualNativeTableOldWorld85 T).enhancement.dg.hom X Y).d n (nativeOldGrade85 T X Y n a))
    rw [nativeOldGradeD85,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

/-- Actual identity-on-objects strict, on *raw* cochains in every
degree. This gives the orientation used by the original Booth caller. -/
def actualNativeTableOldWorldReadEmbedding85 : (actualNativeTableOldWorld85 T).enhancement.dg.Embedding T where
  obj x := x
  arrow := {
    f := nativeOldGradeRead85 T
    one := by
      intro X
      change (nativeOldGrade85 T X X 0).symm ((actualNativeTableOldWorld85 T).enhancement.dg.id X) = T.id X
      apply (nativeOldGrade85 T X X 0).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    mul := by
      intro X Y Z i j n e x y
      obtain ⟨a,rfl⟩ := (nativeOldGrade85 T Y Z i).surjective x
      obtain ⟨b,rfl⟩ := (nativeOldGrade85 T X Y j).surjective y
      change (nativeOldGrade85 T X Z n).symm
        ((actualNativeTableOldWorld85 T).enhancement.dg.m e
          (nativeOldGrade85 T Y Z i a) (nativeOldGrade85 T X Y j b)) =
        T.m e ((nativeOldGrade85 T Y Z i).symm (nativeOldGrade85 T Y Z i a))
          ((nativeOldGrade85 T X Y j).symm (nativeOldGrade85 T X Y j b))
      simp only [nativeOldGradeMul85,LinearEquiv.symm_apply_apply]
    quasi := by
      intro X Y
      apply Cover.quasi
      constructor
      · intro n; exact (nativeOldGrade85 T X Y n).symm.surjective
      · intro n x _ hx
        have hx' : (nativeOldGrade85 T X Y (n+1)).symm x = 0 := hx
        have hzero := (nativeOldGrade85 T X Y (n+1)).symm.injective
          (hx'.trans (map_zero (nativeOldGrade85 T X Y (n+1)).symm).symm)
        subst x
        exact ⟨0,map_zero _,map_zero _⟩ }

#print axioms actualNativeTableOldWorld85
#print axioms actualNativeTableOldWorldReadEmbedding85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end