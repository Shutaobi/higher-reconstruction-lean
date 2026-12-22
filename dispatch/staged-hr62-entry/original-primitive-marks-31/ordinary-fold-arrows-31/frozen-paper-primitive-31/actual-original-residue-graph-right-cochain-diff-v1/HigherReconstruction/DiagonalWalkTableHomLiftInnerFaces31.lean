import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkTableHomLiftSlots31

/-! Unary and binary interior faces on exactly the lowered Walk.
The original signs keep their true prefix degree. -/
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
    inside (homLiftTermsUp31 L f) v a w h =
      componentEquiv (L.hom x z) n
        (inside f (homLiftWalkDown31 L v) ((componentEquiv (L.hom d y) p).symm a)
          (homLiftWalkDown31 L w) (by simpa only [homLiftWalkDown_deg31] using h)) := by
  unfold inside
  rw [homLiftTermsUp_slot31, homLiftComponent_twist31, ← map_neg]
  apply congrArg (fun b : (L.hom x z).X n => componentEquiv (L.hom x z) n b)
  apply congrArg Neg.neg
  refine congrArg₂ twist
    (congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 L v).symm) ?_
  apply slot_congr
  exact homLiftComponent_d_down31 (L.hom d y) p a

theorem homLiftTermsUp_collapse31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (a : ((liftTable L).hom d y).X p)
    (b : ((liftTable L).hom b₀ d).X q) (w : Walk (liftTable L) x b₀)
    (h : v.deg + (p-1+(q-1+w.deg)) + r + 1 = n) :
    collapse (homLiftTermsUp31 L f) v a b w h =
      componentEquiv (L.hom x z) n
        (collapse f (homLiftWalkDown31 L v) ((componentEquiv (L.hom d y) p).symm a)
          ((componentEquiv (L.hom b₀ d) q).symm b) (homLiftWalkDown31 L w)
          (by simpa only [homLiftWalkDown_deg31] using h)) := by
  unfold collapse
  rw [homLiftTermsUp_slot31, homLiftComponent_twist31]
  apply congrArg (fun c : (L.hom x z).X n => componentEquiv (L.hom x z) n c)
  refine congrArg₂ twist
    (congrArg (fun j : ℤ => j+r+(p-1)) (homLiftWalkDown_deg31 L v).symm) ?_
  apply slot_congr
  exact homLiftTable_m_down31 L rfl a b

#print axioms homLiftTermsUp_inside31
#print axioms homLiftTermsUp_collapse31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
