import HigherReconstruction.HHBarStrong

/-!
# §4: the omitted H⁰(Q) = 0 case

The contraction is explicit. For the regular right module it is left
multiplication by u with du = 1. On an arbitrary right module a cycle of
degree i has primitive (-1)^i x u. This latter operation need not be
Q-linear. Minimality is expressed independently of a choice of unit
basis, since the zero vector space has no such basis element.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



namespace DGSide
variable (P)

theorem unit_boundary_iff : Subsingleton P.HZero ↔ ∃ u ∈ P.weight (-1), P.dQ u = 1 := by
  constructor
  · intro h
    exact (P.classZero_boundary 1).mp (h.elim _ _)
  · intro h
    have e := (P.classZero_boundary 1).mpr h
    rw [map_one] at e
    exact subsingleton_of_zero_eq_one e.symm

theorem zero_contraction (h : Subsingleton P.HZero) :
    ∃ H : Q →ₗ[k] Q, (∀ x y, H (x*y) = H x * y) ∧
      (∀ i x, x ∈ P.weight i → H x ∈ P.weight (i-1)) ∧
      ∀ x, P.dQ (H x) + H (P.dQ x) = x := by
  obtain ⟨u,hu,du⟩ := P.unit_boundary_iff.mp h
  refine ⟨LinearMap.mul k Q u,fun x y => (mul_assoc u x y).symm,?_,?_⟩
  · intro i x hx
    rw [show i-1 = -1+i by omega]
    exact P.mul_grade hu hx
  · intro x
    change P.dQ (u*x) + u * P.dQ x = x
    rw [P.dQ_leibniz hu,du,sign_neg_one,neg_smul,one_smul,one_mul,neg_add_cancel_right]

theorem zero_exact (h : Subsingleton P.HZero) (x : Q) (hx : P.dQ x = 0) :
    ∃ y, P.dQ y = x := by
  obtain ⟨H,_,_,e⟩ := P.zero_contraction h
  exact ⟨H x,by simpa [hx] using e x⟩

theorem zero_acyclic (h : Subsingleton P.HZero) (V : Target P X) : V.Acyclic := by
  obtain ⟨u,hu,du⟩ := P.unit_boundary_iff.mp h
  intro i x hx dx
  refine ⟨koszulSign k i • V.action.act u x,?_,?_⟩
  · apply Submodule.smul_mem
    exact V.act_weight hx hu
  · rw [map_smul,V.leibniz i x hx,dx,map_zero,zero_add,du,V.action.one,sign_smul_involutive]

theorem to_zero_quasi (h : Subsingleton P.HZero) (X : Type u)
    [AddCommGroup X] [Module k X] [Subsingleton X] :
    Quasi P.dQ 0 (0 : Q →ₗ[k] X) where
  inj x hx _ _ := by
    obtain ⟨y,hy⟩ := P.zero_exact h x hx
    exact ⟨y,hy.symm⟩
  surj y _ := ⟨0,map_zero _,0,Subsingleton.elim _ _⟩

theorem to_zero_bijective (h : Subsingleton P.HZero) (X : Type u)
    [AddCommGroup X] [Module k X] [Subsingleton X] :
    Function.Bijective (Unary.onH (d:=P.dQ) (e:=0) (F:=(0:Q →ₗ[k] X)) (by simp)) :=
  (Unary.bijective_iff _).mpr (P.to_zero_quasi h X)

theorem minimal_zero (h : Subsingleton P.HZero) (f : X →ₗ[k] Q)
    (chain : P.dQ.comp f = f.comp 0) (qi : Function.Bijective (Unary.onH chain)) :
    Subsingleton X := by
  have z (x : X) : x = 0 := by
    have c : P.dQ (f x) = 0 := by
      rw [← LinearMap.comp_apply,chain,LinearMap.comp_apply,LinearMap.zero_apply,map_zero]
    obtain ⟨y,hy⟩ := P.zero_exact h _ c
    obtain ⟨a,ha⟩ := ((Unary.bijective_iff chain).mp qi).inj x rfl y hy.symm
    exact ha
  exact ⟨fun x y => (z x).trans (z y).symm⟩

theorem zero_suspended (h : Subsingleton P.HZero) (x : Letters k A) (dx : M.d₁ x = 0) :
    ∃ y, M.d₁ y = x := by
  obtain ⟨z,hz⟩ := P.zero_exact h (P.unsuspend x) (by rw [dQ_apply,dx,map_zero,neg_zero])
  obtain ⟨y,rfl⟩ := P.unsuspend.surjective z
  refine ⟨-y,P.unsuspend.injective ?_⟩
  rw [map_neg,map_neg,← dQ_apply,hz]

/-- A basis model naming a nonzero suspended unit only belongs to
the nonzero branch. The zero branch is handled by minimal_zero. -/
theorem nontrivial_of_minimal_transition {B : Type u} {E : Model k B R}
    (t : Transition E M) (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) :
    Nontrivial P.HZero := by
  by_contra! h
  let x : Letters k B := Finsupp.single E.u 1
  have z : E.d₁ x = 0 := E.d₁_unit
  have c : M.d₁ (unary t.f x) = 0 := by
    rw [← LinearMap.comp_apply,E.d₁_unary M t.amap,LinearMap.comp_apply,z,map_zero]
  obtain ⟨y,hy⟩ := P.zero_suspended h _ c
  obtain ⟨a,ha⟩ := ((Unary.bijective_iff _).mp qi).inj x z y hy.symm
  rw [minimal,LinearMap.zero_apply] at ha
  exact one_ne_zero (by simpa [x] using congrArg (fun z : Letters k B => z E.u) ha : (1:k) = 0)

#print axioms unit_boundary_iff
#print axioms zero_contraction
#print axioms zero_acyclic
#print axioms to_zero_bijective
#print axioms minimal_zero
#print axioms nontrivial_of_minimal_transition
end DGSide
end HigherReconstruction.HHBarMap

