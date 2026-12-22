import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkTableHomLiftSlots31

/-! The exact homogeneous unary interior face in the existing Walk convention,
at one explicit output grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31 DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y z d b₀ : S} {p q r n : ℤ}

theorem homLiftTermsUp_inside31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (a : ((liftTable L).hom d y).X p)
    (w : Walk (liftTable L) x d)
    (h : v.deg + (p-1+w.deg) + r + 1 = n) :
    inside (n:=n) (homLiftTermsUp31 L f) v a w h =
      componentEquiv (L.hom x z) n
        (inside (n:=n) f (homLiftWalkDown31 L v) ((componentEquiv (L.hom d y) p).symm a)
          (homLiftWalkDown31 L w) (by simpa only [homLiftWalkDown_deg31] using h)) := by
  unfold inside
  rw [homLiftTermsUp_slot31, homLiftComponent_twist31, map_neg (componentEquiv (L.hom x z) n)]
  apply congrArg Neg.neg
  apply congrArg (fun b : (L.hom x z).X n => componentEquiv (L.hom x z) n b)
  refine congrArg₂ twist
    (congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 L v).symm) ?_
  apply slot_congr
  exact homLiftComponent_d_down31 (L.hom d y) p a

#print axioms homLiftTermsUp_inside31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
