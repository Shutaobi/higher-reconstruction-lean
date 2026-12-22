import HigherReconstruction.LKProduct
import HigherReconstruction.PeifferCountRows

/-! Read the given native degree-minus-one homotopy using its already
chosen original basis and position embedding. Only its finite repr
support enters the coefficient cover. No second basis is chosen. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small
open DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}

open scoped Classical in
theorem nativeChosenHomotopyRow_cover21 (S : ShiftRows D E T) (o : Slot.{u})
    (h : (Ch S o o).X (-1)) :
    Cover (fun L : Subfield k => ∃ z : IX S o o (-1) →₀ L,
      rowChange L.subtype (IX S o o (-1)) z = (B S o o (-1)).repr h ∧
      rowChange L.subtype (Letter S) (Finsupp.embDomain (pos S o o (-1)) z) =
        linear S o o (-1) h ∧
      z.support = ((B S o o (-1)).repr h).support) := by
  let w : IX S o o (-1) →₀ k := (B S o o (-1)).repr h
  have c := Cover.all (P:=fun (a : w.support) (L : Subfield k) =>
    ∃ b : L, L.subtype b = w a) (fun a => Cover.scalar (w a))
  refine c.imp ?_
  intro L read
  have atIndex (a : IX S o o (-1)) : ∃ b : L, L.subtype b = w a := by
    by_cases ha : a ∈ w.support
    · exact read ⟨a,ha⟩
    · have hz : w a = 0 := by
        by_contra hn
        exact ha (Finsupp.mem_support_iff.mpr hn)
      exact ⟨0,(map_zero L.subtype).trans hz.symm⟩
  obtain ⟨z,hz⟩ := lift_rows L.subtype (map_zero L.subtype) L.subtype.injective w atIndex
  have hrow : rowChange L.subtype (IX S o o (-1)) z = w := hz
  refine ⟨z,hrow,?_,?_⟩
  · rw [linear_apply,encode]
    let e := pos S o o (-1)
    change rowChange L.subtype (Letter S) (Finsupp.embDomain e z) = Finsupp.embDomain e w
    apply Finsupp.ext
    intro a
    change L.subtype (Finsupp.embDomain e z a) = Finsupp.embDomain e w a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b,rfl⟩ := ha
      rw [Finsupp.embDomain_apply,Finsupp.embDomain_apply]
      exact DFunLike.congr_fun hrow b
    · rw [Finsupp.embDomain_notin_range _ _ _ ha,Finsupp.embDomain_notin_range _ _ _ ha,map_zero]
  · exact (row_support L.subtype z).symm.trans (congrArg Finsupp.support hrow)

#print axioms nativeChosenHomotopyRow_cover21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
