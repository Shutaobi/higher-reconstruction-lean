import HigherReconstruction.DiagonalWalkActualGraphRightHomLift31

/-! On one cochain, up is evaluation at the same word with every
homogeneous letter lowered, followed by the fixed output up. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable (L : Table.{u,v,w} k S) {x y z : S} {p r n : ℤ}

def homLiftWalkDown31 (w : Walk (liftTable L) x y) : Walk L x y :=
  Walk.rec (motive := fun y _ => Walk L x y) (.nil x)
    (fun {y z p} a _ ih => .cons ((componentEquiv (L.hom y z) p).symm a) ih) w

theorem homLiftWalkDown_cons31
    (a : ((liftTable L).hom y z).X p) (w : Walk (liftTable L) x y) :
    homLiftWalkDown31 L (.cons a w) =
      .cons ((componentEquiv (L.hom y z) p).symm a) (homLiftWalkDown31 L w) := rfl

theorem homLiftWalkDown_deg31 (w : Walk (liftTable L) x y) :
    (homLiftWalkDown31 L w).deg = w.deg := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [homLiftWalkDown_cons31, deg_cons, ih]

def homLiftTermsUp31 (f : TermsAt L r) : TermsAt (liftTable L) r :=
  fun {x y n} w e => componentEquiv (L.hom x y) n
    (f (homLiftWalkDown31 L w) ((congrArg (· + r) (homLiftWalkDown_deg31 L w)).trans e))

variable {L} {M : Table.{u,v,t} k T} {x y : T} in
theorem homLiftWalkDown_right31 (F : L.Embedding M) (w : Walk (liftTable M) x y) :
    homLiftWalkDown31 (Graph.glue F) (w.map (Graph.rightHomLift31 F)) =
      (homLiftWalkDown31 M w).map (Graph.right F) := by
  induction w with
  | nil => rfl
  | @cons y₁ z₁ p₁ a w ih =>
    rw [map_cons, homLiftWalkDown_cons31, homLiftWalkDown_cons31, map_cons, ih]
    let E₀ := componentEquiv (M.hom y₁ z₁) p₁
    let E₁ := componentEquiv ((Graph.glue F).hom (.inr y₁) (.inr z₁)) p₁
    have hUp : (Graph.rightHomLift31 F).push y₁ z₁ p₁ a =
        E₁ ((Graph.right F).push y₁ z₁ p₁ (E₀.symm a)) := by
      calc
        _ = (Graph.rightHomLift31 F).push y₁ z₁ p₁ (E₀ (E₀.symm a)) :=
          congrArg (fun b => (Graph.rightHomLift31 F).push y₁ z₁ p₁ b)
            (E₀.apply_symm_apply a).symm
        _ = _ := Graph.rightHomLift_push_up31 F y₁ z₁ p₁ (E₀.symm a)
    have hDown : E₁.symm ((Graph.rightHomLift31 F).push y₁ z₁ p₁ a) =
        (Graph.right F).push y₁ z₁ p₁ (E₀.symm a) :=
      (congrArg (fun b => E₁.symm b) hUp).trans (E₁.symm_apply_apply _)
    exact congrArg (fun b => cons b ((homLiftWalkDown31 M w).map (Graph.right F))) hDown

#print axioms homLiftWalkDown_deg31
#print axioms homLiftTermsUp31
#print axioms homLiftWalkDown_right31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
