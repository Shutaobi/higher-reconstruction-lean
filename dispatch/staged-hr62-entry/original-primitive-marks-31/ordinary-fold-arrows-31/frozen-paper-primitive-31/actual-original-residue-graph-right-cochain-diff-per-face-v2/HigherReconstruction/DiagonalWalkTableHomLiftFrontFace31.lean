import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkLinear

/-! The exact first outer face in the existing Walk convention,
at one explicit output grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31 DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y z : S} {p r n : ℤ}

theorem homLiftTermsUp_front31 (f : TermsAt L r)
    (w : Walk (liftTable L) x z) (h : w.deg+r+1=n) :
    front (n:=n) (homLiftTermsUp31 L f) w h =
      componentEquiv (L.hom x z) n
        (front (n:=n) f (homLiftWalkDown31 L w) (by simpa only [homLiftWalkDown_deg31] using h)) := by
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

#print axioms homLiftTermsUp_front31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
