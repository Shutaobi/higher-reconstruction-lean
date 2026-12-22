import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkTableHomLiftSlots31

/-! The exact homogeneous binary interior face in the existing Walk convention,
at one explicit output grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31 DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y z d b₀ : S} {p q r n : ℤ}

theorem homLiftTermsUp_collapse31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (a : ((liftTable L).hom d y).X p)
    (b : ((liftTable L).hom b₀ d).X q) (w : Walk (liftTable L) x b₀)
    (h : v.deg + (p-1+(q-1+w.deg)) + r + 1 = n) :
    collapse (n:=n) (homLiftTermsUp31 L f) v a b w h =
      componentEquiv (L.hom x z) n
        (collapse (n:=n) f (homLiftWalkDown31 L v) ((componentEquiv (L.hom d y) p).symm a)
          ((componentEquiv (L.hom b₀ d) q).symm b) (homLiftWalkDown31 L w)
          (by simpa only [homLiftWalkDown_deg31] using h)) := by
  unfold collapse
  rw [homLiftTermsUp_slot31, homLiftComponent_twist31]
  apply congrArg (fun c : (L.hom x z).X n => componentEquiv (L.hom x z) n c)
  refine congrArg₂ twist
    (congrArg (fun j : ℤ => j+r+(p-1)) (homLiftWalkDown_deg31 L v).symm) ?_
  apply slot_congr
  exact homLiftTable_m_down31 L rfl a b

#print axioms homLiftTermsUp_collapse31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
