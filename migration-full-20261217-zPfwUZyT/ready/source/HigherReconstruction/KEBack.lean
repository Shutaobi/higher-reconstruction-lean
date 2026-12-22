import HigherReconstruction.KDOriginal

/-! Pull back the *same* MF realization; transport to ΓM recovers its exact H* map. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HHPrimitive.COS
universe u v
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 120000
variable {k : Type u} [Field k] {O U : Type v}
    {C : Cat.{u} O} {D : Cat.{u} U} [Enriched k C] [Enriched k D]
    {A : DG k C} {L : DG k D} {f : O → U} {F : Functor C D f} {Q : O}
    {R S : AlgebraDG k} {X Y : U}

def Iso.back0 (d : D.Iso X Y 0) : D.Iso Y X 0 :=
  ⟨d.inv,d.hom,by simpa only [neg_zero] using d.cog,
    by simpa only [neg_zero] using d.grade,d.right,d.left⟩

theorem Iso.back0_H (d : D.Iso X Y 0) (j : ℤ) (x : D.W Y Y j) :
    d.transport j (d.back0.transport j x) = x := (d.transport j).apply_symm_apply x

namespace DG.Strict
variable (p : Strict A L F) (src : Edge R (A.endDG Q))
    (gen : C.Generator Q) (h : p.Comparison src)
    (d : D.Iso (f Q) Y 0) (z : Zigzag S (L.endDG Y))

theorem across_return (j : ℤ) (x : H S j) :
    (p.originalAt src gen h d).target.equiv j
      ((Interval.across L d.back0 z).equiv j x) = z.equiv j x := by
  apply (L.cohom Y Y j).injective
  rw [p.originalAt_target,← Interval.across_H,Iso.back0_H]

theorem exact_unary (x : H R 0) (a : H S 0) :
    (p.literal src h).xi.onH 0 x = (Interval.across L d.back0 z).equiv 0 a ↔
      (p.originalAt src gen h d).target.equiv 0 ((p.literal src h).xi.onH 0 x) =
        z.equiv 0 a := by
  rw [← p.across_return src gen h d z 0 a]
  exact ((p.originalAt src gen h d).target.equiv 0).injective.eq_iff.symm

#print axioms across_return
#print axioms exact_unary
end DG.Strict
end HigherReconstruction.Periodic.Cat
