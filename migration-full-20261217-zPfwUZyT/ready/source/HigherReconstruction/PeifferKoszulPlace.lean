import HigherReconstruction.PeifferKoszulTerm

/-! # Transport of the homogeneous summands through signed cones -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive HHBarMap HHArityCone MulOpposite
universe u
variable {k Λ I X Y F : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y]


namespace Term
variable (h : Shape P)

def baseTerm [Module.Projective Λᵐᵒᵖ X] : Term (base h X) 0 X where
  i := LinearMap.id
  π := LinearMap.id
  ret _ := rfl
  at_degree x := by rw [neg_zero];exact at_zero (P:=P) (X:=X) x
  recover _ _ := rfl
  kills j hj x hx := off_zero (P:=P) (X:=X) (i:=j) (by omega) hx
  i_act b x := by
    change op b • x = op (P.π b) • x
    rw [h.id]
  π_act b x := by
    change X at x
    change op (P.π b) • x = op b • x
    rw [h.id]

variable {Z : Type u} [AddCommGroup Z] [Module k Z] [Module Λᵐᵒᵖ Z] [IsScalarTower k Λᵐᵒᵖ Z]
  [Module.Projective Λᵐᵒᵖ Z]
  (j : X →ₗ[Λᵐᵒᵖ] Z) (D : Resolution P (rightAct k Λ X))
  (p : Z →ₗ[Λᵐᵒᵖ] Y) (inj : Function.Injective j) (onto : Function.Surjective p)
  (exactness : ∀ x, p x = 0 ↔ ∃ y, j y = x)

def head (zero : ∀ x ∈ D.dg.weight 1, x = 0) :
    Term (combine j D h p inj onto exactness) 0 Z where
  i := LinearMap.inl k Z D.X
  π := LinearMap.fst k Z D.X
  ret _ := rfl
  at_degree _ := by rw [neg_zero];exact ⟨at_zero _,Submodule.zero_mem _⟩
  recover := by
    rintro ⟨a,b⟩ h'
    have e := zero b (by simpa using h'.2)
    exact Prod.ext rfl e.symm
  kills i hi x hx := off_zero (P:=P) (X:=Z) (i:=i) (by omega) hx.1
  i_act b x := by
    change (op b • x,0) = (op (P.π b) • x,D.dg.action.act b 0)
    rw [h.id,map_zero]
  π_act b x := by
    change op (P.π b) • x.1 = op b • x.1
    rw [h.id]

def shift {n : ℤ} (m : Term D n F) (hn : 0 ≤ n) :
    Term (combine j D h p inj onto exactness) (n+1) F where
  i := (LinearMap.inr k Z D.X).comp m.i
  π := m.π.comp (LinearMap.snd k Z D.X)
  ret := m.ret
  at_degree x := by
    refine ⟨Submodule.zero_mem _,?_⟩
    change m.i x ∈ D.dg.weight (-(n+1)+1)
    rw [show -(n+1)+1 = -n by omega]
    exact m.at_degree _
  recover := by
    rintro ⟨a,b⟩ hb
    have az : a = 0 := off_zero (P:=P) (X:=Z) (i:=-(n+1)) (by omega) hb.1
    have e : b ∈ D.dg.weight (-(n+1)+1) := hb.2
    rw [show -(n+1)+1 = -n by omega] at e
    exact Prod.ext az.symm (m.recover b e)
  kills i hi x hx := m.kills (i+1) (by omega) x.2 hx.2
  i_act b x := by
    change (0,m.i (op b • x)) = ((single P Z).action.act b 0,D.dg.action.act b (m.i x))
    rw [map_zero,m.i_act]
  π_act b x := m.π_act b x.2

#print axioms baseTerm
#print axioms head
#print axioms shift
end Term
end HigherReconstruction.PeifferBar.NCCR.Ord
