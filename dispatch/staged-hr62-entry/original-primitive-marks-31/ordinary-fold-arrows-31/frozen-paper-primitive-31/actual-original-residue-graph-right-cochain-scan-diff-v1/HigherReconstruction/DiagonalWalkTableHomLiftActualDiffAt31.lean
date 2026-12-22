import HigherReconstruction.DiagonalWalkTableHomLiftSignedScan31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31
import HigherReconstruction.DiagonalWalkActualHochschild31

/-! The original all-word differential applied to one actual up
cochain, tested at the exact same homogeneous Hom component. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,max u v,w} k S)
variable {x y : S} {r n : ℤ}

theorem homLiftActualWalkDiff_at31 (f : multilinearTerms31 L r)
    (w : Walk (liftTable L) x y) (h : w.deg+r=n) :
    rawCoeff31 ((multilinearDiff31 (liftTable L) r (homLiftActualWalkCochain31 L f)).val)
        w (show w.deg+(r+1)=n+1 by omega) =
      componentEquiv (L.hom x y) (n+1)
        (rawCoeff31 ((multilinearDiff31 L r f).val) (homLiftWalkDown31 L w)
          (show (homLiftWalkDown31 L w).deg+(r+1)=n+1 by rw [homLiftWalkDown_deg31]; omega)) := by
  have h₀ : (homLiftWalkDown31 L w).deg+r=n := by
    simpa only [homLiftWalkDown_deg31] using h
  change rawCoeff31 (rawDiff31 (liftTable L) r ((homLiftActualWalkCochain31 L f).val)) w _ =
    componentEquiv (L.hom x y) (n+1) (rawCoeff31 (rawDiff31 L r f.val) (homLiftWalkDown31 L w) _)
  rw [rawDiff31_read w h,rawDiff31_read (homLiftWalkDown31 L w) h₀,
    homLiftActualWalkCochain_coeff31,homLiftTermsUp_rhs31]
  unfold homLiftTermsUp31
  rw [compEquiv_d,map_sub]

#print axioms homLiftActualWalkDiff_at31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
