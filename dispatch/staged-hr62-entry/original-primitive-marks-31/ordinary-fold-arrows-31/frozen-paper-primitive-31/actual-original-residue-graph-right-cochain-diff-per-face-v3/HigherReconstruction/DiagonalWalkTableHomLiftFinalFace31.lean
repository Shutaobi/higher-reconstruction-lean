import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkLinear

/-! The exact last outer face in the existing Walk convention,
at one explicit output grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31 DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y z : S} {p r n : ℤ}

theorem homLiftTermsUp_final31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (a : ((liftTable L).hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    finalFace (n:=n) (homLiftTermsUp31 L f) v a h =
      componentEquiv (L.hom x z) n
        (finalFace (n:=n) f (homLiftWalkDown31 L v) ((componentEquiv (L.hom x y) p).symm a)
          (by simpa only [homLiftWalkDown_deg31] using h)) := by
  unfold finalFace homLiftTermsUp31
  rw [homLiftTable_m_upLeft31,homLiftComponent_twist31, map_neg (componentEquiv (L.hom x z) n)]
  apply congrArg Neg.neg
  apply congrArg (fun b : (L.hom x z).X n => componentEquiv (L.hom x z) n b)
  exact congrArg₂ twist
    (congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 L v).symm)
    (mleft f (homLiftWalkDown31 L v) _)

#print axioms homLiftTermsUp_final31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
