import HigherReconstruction.KCFill

/-! The two projections are quasi-isomorphisms; their strict zigzag induces the specified conjugation. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable (B : DG k C) {X Y Z : O} {i j l : ℤ}

variable (f : B.chain.Cy X Y 0) (e : C.Iso X Y 0) (hf : read B f = e.hom)

include hf in
theorem src_equiv : (src B f).QuasiIso := by
  intro j
  refine ⟨?_,onto_src B f e hf j⟩
  intro x y h
  have r := square_read B f e hf j x
  rw [h,square_read B f e hf j y] at r
  have t : (tgt B f).onH j x = (tgt B f).onH j y := (B.cohom Y Y j).injective r.symm
  exact sub_eq_zero.mp (jointly B f e hf (x-y)
    (by rw [map_sub,h,sub_self]) (by rw [map_sub,t,sub_self]))

include hf in
theorem tgt_equiv : (tgt B f).QuasiIso := by
  intro j
  apply (Function.Bijective.of_comp_iff' (B.cohom Y Y j).bijective _).mp
  have h : ⇑(B.cohom Y Y j) ∘ (tgt B f).onH j =
      (e.transport j) ∘ ((B.cohom X X j) ∘ (src B f).onH j) :=
    funext fun w => (square_read B f e hf j w).symm
  rw [h]
  exact (e.transport j).bijective.comp ((B.cohom X X j).bijective.comp
    (src_equiv B f e hf j))

def inside : Edge (span B f) (B.endDG X) := ⟨src B f,src_equiv B f e hf⟩
def outside : Edge (span B f) (B.endDG Y) := ⟨tgt B f,tgt_equiv B f e hf⟩

def cross {T : AlgebraDG k} (u : Zigzag T (B.endDG X)) : Zigzag T (B.endDG Y) :=
  (u.bwd (inside B f e hf)).fwd (outside B f e hf)

theorem cross_H {T : AlgebraDG k} (u : Zigzag T (B.endDG X))
    (j : ℤ) (a : H T j) :
    e.transport j (B.cohom X X j (u.equiv j a)) =
      B.cohom Y Y j ((cross B f e hf u).equiv j a) := by
  let z := ((inside B f e hf).equiv j).symm (u.equiv j a)
  have t := square_read B f e hf j z
  change e.transport j (B.cohom X X j ((inside B f e hf).equiv j z)) =
    B.cohom Y Y j ((outside B f e hf).equiv j z) at t
  unfold z at t
  rw [LinearEquiv.apply_symm_apply] at t
  rw [cross,Zigzag.equiv_fwd,Zigzag.equiv_bwd,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  exact t

#print axioms src_equiv
#print axioms tgt_equiv
#print axioms cross
#print axioms cross_H

end HigherReconstruction.Periodic.Cat.DG.Interval
