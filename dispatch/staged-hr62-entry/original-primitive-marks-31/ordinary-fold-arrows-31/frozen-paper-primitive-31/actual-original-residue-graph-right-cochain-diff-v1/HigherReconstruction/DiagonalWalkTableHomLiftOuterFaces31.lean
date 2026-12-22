import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkLinear

/-! First and last outer faces of the actual Hochschild convention.
In the last face the retained minus sign is part of the conclusion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31 DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y z : S} {p r n : ℤ}

theorem homLiftTermsUp_front31 (f : TermsAt L r)
    (w : Walk (liftTable L) x z) (h : w.deg+r+1=n) :
    front (homLiftTermsUp31 L f) w h =
      componentEquiv (L.hom x z) n
        (front f (homLiftWalkDown31 L w) (by simpa only [homLiftWalkDown_deg31] using h)) := by
  cases w with
  | nil =>
    change front (homLiftTermsUp31 L f) (.nil x) h =
      componentEquiv (L.hom x x) n (front f (.nil x) h)
    rw [front_nil,front_nil,map_zero]
  | @cons y z p a w =>
    have h₀ : p-1+(homLiftWalkDown31 L w).deg+r+1=n := by
      simpa only [homLiftWalkDown_deg31] using h
    change front (homLiftTermsUp31 L f) (.cons a w) h =
      componentEquiv (L.hom x z) n
        (front f (.cons ((componentEquiv (L.hom y z) p).symm a) (homLiftWalkDown31 L w)) h₀)
    rw [front_cons,front_cons]
    unfold homLiftTermsUp31
    rw [homLiftTable_m_upRight31,homLiftComponent_twist31]
    apply congrArg (fun b : (L.hom x z).X n => componentEquiv (L.hom x z) n b)
    exact congrArg (twist (r*(p-1))) (mright f (homLiftWalkDown31 L w) _)

theorem homLiftTermsUp_final31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (a : ((liftTable L).hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    finalFace (homLiftTermsUp31 L f) v a h =
      componentEquiv (L.hom x z) n
        (finalFace f (homLiftWalkDown31 L v) ((componentEquiv (L.hom x y) p).symm a)
          (by simpa only [homLiftWalkDown_deg31] using h)) := by
  unfold finalFace homLiftTermsUp31
  rw [homLiftTable_m_upLeft31,homLiftComponent_twist31,← map_neg]
  apply congrArg (fun b : (L.hom x z).X n => componentEquiv (L.hom x z) n b)
  apply congrArg Neg.neg
  exact congrArg₂ twist
    (congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 L v).symm)
    (mleft f (homLiftWalkDown31 L v) _)

#print axioms homLiftTermsUp_front31
#print axioms homLiftTermsUp_final31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
