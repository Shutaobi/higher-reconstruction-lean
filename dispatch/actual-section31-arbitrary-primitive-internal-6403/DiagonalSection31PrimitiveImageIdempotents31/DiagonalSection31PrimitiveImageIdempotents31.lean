import HigherReconstruction.DiagonalBRTVSummand
import HigherReconstruction.DiagonalNilSummand

/-! The frozen notion of primitive is a nonzero primitive idempotent
in the original degree-zero end ring. A given splitting of that
idempotent therefore has no nontrivial idempotents in its own H-zero
end ring. This uses the actual closed-class composition of the table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Karoubi

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {U V : S}
local infixr:78 " ⊚ " => L.comp (zero_add 0)

structure PrimitiveHZeroIdempotent31 (e : L.Hom V V 0) : Prop where
  idem : e ⊚ e = e
  nonzero : e ≠ 0
  minimal : ∀ f : L.Hom V V 0, f ⊚ f = f → e ⊚ f = f → f ⊚ e = f → f=0 ∨ f=e

theorem primitive_image_idempotents31
    (i : L.Hom U V 0) (p : L.Hom V U 0) (split : p ⊚ i = L.ident U)
    (h : PrimitiveHZeroIdempotent31 (i ⊚ p)) :
    L.ident U ≠ 0 ∧ ∀ a : L.Hom U U 0, a ⊚ a = a → a=0 ∨ a=L.ident U := by
  let c : L.Hom U U 0 → L.Hom V V 0 := fun a => i ⊚ (a ⊚ p)
  have cmul (a b : L.Hom U U 0) : c a ⊚ c b = c (a ⊚ b) := by
    change (i ⊚ (a ⊚ p)) ⊚ (i ⊚ (b ⊚ p)) = i ⊚ ((a ⊚ b) ⊚ p)
    rw [assoc i,assoc a,← assoc p i,split,(unitH (b ⊚ p)).1,assoc a b p]
  have read (a : L.Hom U U 0) : p ⊚ ((c a) ⊚ i) = a := by
    change p ⊚ ((i ⊚ (a ⊚ p)) ⊚ i) = a
    rw [assoc i,← assoc p i,split,(unitH ((a ⊚ p) ⊚ i)).1,
      assoc a,split,(unitH a).2]
  have inj : Function.Injective c := by
    intro a b t
    exact (read a).symm.trans ((congrArg (fun z => p ⊚ (z ⊚ i)) t).trans (read b))
  have c₀ : c 0 = 0 := by
    change i ⊚ (0 ⊚ p) = 0
    obtain ⟨q,hq⟩ := (DiagonalClasses.exacts (L.hom V U) 0).mkQ_surjective p
    have qp : degreeZero (L:=L) q = p := hq
    have q₀ : (0 : L.Hom U U 0) ⊚ p = 0 := by
      rw [← qp]
      exact (preH (L:=L) (W:=U) q (0 : L.Hom U U 0)).symm.trans (map_zero _)
    rw [q₀]
    obtain ⟨t,ht⟩ := (DiagonalClasses.exacts (L.hom U V) 0).mkQ_surjective i
    have ti : degreeZero (L:=L) t = i := ht
    rw [← ti]
    exact (postH (L:=L) (W:=V) t (0 : L.Hom V U 0)).symm.trans (map_zero _)
  have c₁ : c (L.ident U) = i ⊚ p := by
    change i ⊚ ((L.ident U) ⊚ p) = i ⊚ p
    rw [(unitH p).1]
  refine ⟨?_,?_⟩
  · intro e
    apply h.nonzero
    exact c₁.symm.trans ((congrArg c e).trans c₀)
  · intro a a₂
    have f₂ : c a ⊚ c a = c a := (cmul a a).trans (congrArg c a₂)
    have ef : (i ⊚ p) ⊚ c a = c a := by
      rw [← c₁,cmul,(unitH a).1]
    have fe : c a ⊚ (i ⊚ p) = c a := by
      rw [← c₁,cmul,(unitH a).2]
    exact (h.minimal (c a) f₂ ef fe).imp
      (fun e => inj (e.trans c₀.symm)) (fun e => inj (e.trans c₁.symm))

#print axioms primitive_image_idempotents31
end HigherReconstruction.PointRecovery.Morita.Table.Karoubi
end
