import HigherReconstruction.DiagonalBRTVStrictPresentedFrameDegree31

/-! The strict map on the actual two dg frames preserves the real
suspended product, including the source sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.DiagonalTower HigherReconstruction.DiagonalWeights
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 105000

theorem strictFrameDegree_mul31 {p q n : ℤ} (he : p+q=n)
    (x : D.c.X p) (y : D.c.X q) :
    taylor s
      (letter (U.strictFrameDegree31 V f p ((U.frame p).symm x)).val *
       letter (U.strictFrameDegree31 V f q ((U.frame q).symm y)).val) =
    (U.strictFrameDegree31 V f n
      ((U.frame n).symm (koszulSign k (p-1) • D.m he x y))).val := by
  have e :
      f.f.app n (koszulSign k (p-1) • D.m he x y) =
        koszulSign k (p-1) • E.m he (f.f.app p x) (f.f.app q y) :=
    (map_smul (f.f.app n) (koszulSign k (p-1)) (D.m he x y)).trans
      (congrArg (fun z : E.c.X n => koszulSign k (p-1) • z) (f.mul he x y))
  simp only [U.strictFrameDegree_code31 V f]
  exact (V.mul he (f.f.app p x) (f.f.app q y)).symm.trans (congrArg (V.code n) e.symm)

#print axioms strictFrameDegree_mul31
end HigherReconstruction.Characteristic.Unfold.Presented
