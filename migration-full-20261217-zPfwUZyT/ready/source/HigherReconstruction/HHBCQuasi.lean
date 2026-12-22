import HigherReconstruction.HHBCComparison
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ A Q R B I S T X Y Z : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T]

variable {j : Arrow D P} {q : R →ₐ[k] A} {U : RightAct k A S}
  {E : Resolution D (inflate q U)} {F : Resolution P U}

theorem Comparison.quasi (l : Comparison j E F) :
    QIso E.dg (j.pull F.dg) l.map := by
  refine ⟨l.right,l.grade,l.chain,?_,?_⟩
  · intro i y hy cy
    have h : ∃ x ∈ E.dg.weight i, E.dg.δ x = 0 ∧ E.ε x = F.ε y := by
      by_cases hi : i = 0
      · subst i; exact E.lift (F.ε y)
      · have e := F.ε_grade hy
        change F.ε y ∈ (if i=0 then ⊤ else ⊥ : Submodule k S) at e
        rw [if_neg hi,Submodule.mem_bot] at e
        exact ⟨0,Submodule.zero_mem _,map_zero _,(map_zero E.ε).trans e.symm⟩
    obtain ⟨x,hx,cx,ex⟩ := h
    refine ⟨x,hx,cx,F.reflect i _ (Submodule.sub_mem _ hy (l.grade i x hx)) ?_ ?_⟩
    · change F.dg.δ y = 0 at cy
      rw [map_sub,l.chain,cx,map_zero,cy,sub_self]
    · rw [map_sub,l.over x cx,ex,sub_self]
  · intro i x hx cx e
    obtain ⟨z,_,hz⟩ := e
    apply E.reflect i x hx cx
    rw [← l.over x cx,← hz]
    exact F.chain z

#print axioms Comparison.quasi
end HigherReconstruction.PeifferBar.NCCR.BCL
end
