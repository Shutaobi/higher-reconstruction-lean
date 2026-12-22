import HigherReconstruction.DiagonalWalkTableHomLiftOneTerms31
import HigherReconstruction.DiagonalWalkRecursion

/-! These are the actual Hom-up/down operations used in the frozen
signed Walk differential. The exponent is not changed by a lift. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31 DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem homLiftComponent_twist31 (C : Cochain.{u,v} k) (n e : ℤ) (x : C.X n) :
    twist e (componentEquiv C n x) = componentEquiv C n (twist e x) := by
  by_cases h : e % 2 = 0 <;> simp [DiagonalWeights.twist,h]

theorem homLiftComponent_d_down31 (C : Cochain.{u,v} k) (p : ℤ) (a : (liftCochain C).X p) :
    (componentEquiv C (p+1)).symm ((liftCochain C).d p a) =
      C.d p ((componentEquiv C p).symm a) := rfl

variable (L : Table.{u,v,w} k S) {x y z : S} {p q n : ℤ}

theorem homLiftTable_m_down31 (e : p+q=n)
    (a : ((liftTable L).hom y z).X p) (b : ((liftTable L).hom x y).X q) :
    (componentEquiv (L.hom x z) n).symm ((liftTable L).m e a b) =
      L.m e ((componentEquiv (L.hom y z) p).symm a)
        ((componentEquiv (L.hom x y) q).symm b) := rfl

theorem homLiftTable_m_upRight31 (e : p+q=n)
    (a : ((liftTable L).hom y z).X p) (b : (L.hom x y).X q) :
    (liftTable L).m e a (componentEquiv (L.hom x y) q b) =
      componentEquiv (L.hom x z) n (L.m e ((componentEquiv (L.hom y z) p).symm a) b) := rfl

theorem homLiftTable_m_upLeft31 (e : p+q=n)
    (a : (L.hom y z).X p) (b : ((liftTable L).hom x y).X q) :
    (liftTable L).m e (componentEquiv (L.hom y z) p a) b =
      componentEquiv (L.hom x z) n (L.m e a ((componentEquiv (L.hom x y) q).symm b)) := rfl

#print axioms homLiftComponent_twist31
#print axioms homLiftComponent_d_down31
#print axioms homLiftTable_m_down31
#print axioms homLiftTable_m_upRight31
#print axioms homLiftTable_m_upLeft31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
