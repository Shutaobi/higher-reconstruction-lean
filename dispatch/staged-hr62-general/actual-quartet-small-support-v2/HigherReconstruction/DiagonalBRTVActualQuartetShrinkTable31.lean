import HigherReconstruction.DiagonalBRTVActualQuartetShrinkMultiplication31

/-! Actual small Hom tables with all the original operations. The
same degreewise inclusion reflects every raw dg law, including
the true signed Leibniz rule on arbitrary homogeneous morphisms. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
universe u g
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r)
variable (v : QuartetShrinkVertex31)

def shrunkTable31 : Table.{u,u,u} k (O v) where
  hom := D.shrunkCochain31 v
  id := D.shrunkIdent31 v
  m := D.shrunkMul31 v
  closed A := by
    apply D.shrunkGradeIncl_injective31 v A A 1
    rw [map_zero]
    exact (D.shrunkCochain_read31 v A A 0 (D.shrunkIdent31 v A)).trans
      ((congrArg (((D.tab v).hom A A).d 0) (D.shrunkIdent_read31 v A)).trans ((D.tab v).closed A))
  unit := by
    intro A B p x
    let X := D.shrunkGradeIncl31 v A B p x
    constructor
    · apply D.shrunkGradeIncl_injective31 v A B p
      exact (D.shrunkMul_read31 v (zero_add p) (D.shrunkIdent31 v B) x).trans
        ((congrArg (fun z => (D.tab v).m (zero_add p) z X) (D.shrunkIdent_read31 v B)).trans
          ((D.tab v).unit X).1)
    · apply D.shrunkGradeIncl_injective31 v A B p
      exact (D.shrunkMul_read31 v (add_zero p) x (D.shrunkIdent31 v A)).trans
        ((congrArg ((D.tab v).m (add_zero p) X) (D.shrunkIdent_read31 v A)).trans
          ((D.tab v).unit X).2)
  assoc := by
    intro A B C E p q r n t e h x y z
    apply D.shrunkGradeIncl_injective31 v A E t
    let X := D.shrunkGradeIncl31 v C E p x
    let Y := D.shrunkGradeIncl31 v B C q y
    let Z := D.shrunkGradeIncl31 v A B r z
    let e' : p+(q+r)=t := by omega
    let h' : q+r=q+r := rfl
    have hl := (D.shrunkMul_read31 v h (D.shrunkMul31 v e x y) z).trans
      (congrArg (fun u => (D.tab v).m h u Z) (D.shrunkMul_read31 v e x y))
    have hr := (D.shrunkMul_read31 v e' x (D.shrunkMul31 v h' y z)).trans
      (congrArg ((D.tab v).m e' X) (D.shrunkMul_read31 v h' y z))
    exact hl.trans (((D.tab v).assoc e h X Y Z).trans hr.symm)
  leibniz := by
    intro A B C p q n e x y
    apply D.shrunkGradeIncl_injective31 v A C (n+1)
    let X := D.shrunkGradeIncl31 v B C p x
    let Y := D.shrunkGradeIncl31 v A B q y
    let e₁ : p+1+q=n+1 := by omega
    let e₂ : p+(q+1)=n+1 := by omega
    let dx := (D.shrunkCochain31 v B C).d p x
    let dy := (D.shrunkCochain31 v A B).d q y
    let u := D.shrunkMul31 v e₁ dx y
    let w := D.shrunkMul31 v e₂ x dy
    have hl := (D.shrunkCochain_read31 v A C n (D.shrunkMul31 v e x y)).trans
      (congrArg (((D.tab v).hom A C).d n) (D.shrunkMul_read31 v e x y))
    have hr₁ := (D.shrunkMul_read31 v e₁ dx y).trans
      (congrArg (fun z => (D.tab v).m e₁ z Y) (D.shrunkCochain_read31 v B C p x))
    have hr₂ := (D.shrunkMul_read31 v e₂ x dy).trans
      (congrArg ((D.tab v).m e₂ X) (D.shrunkCochain_read31 v A B q y))
    have hr := (map_add (D.shrunkGradeIncl31 v A C (n+1)) u (DiagonalWeights.twist p w)).trans
      (congrArg₂ (· + ·) hr₁ ((D.shrunkTwist_read31 v p w).trans (congrArg (DiagonalWeights.twist p) hr₂)))
    exact hl.trans (((D.tab v).leibniz e X Y).trans hr.symm)

#print axioms shrunkTable31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
