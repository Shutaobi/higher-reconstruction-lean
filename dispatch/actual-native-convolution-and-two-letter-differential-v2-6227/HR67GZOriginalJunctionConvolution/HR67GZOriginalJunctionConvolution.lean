import HigherReconstruction.HR67GZOriginalJunctionEquiv
import HigherReconstruction.GZLiteralAtoms

/-! The same finite matching junction reads as the product of the
original first-letter and suffix word columns in literal path
convolution. The finite coefficient is zero off its exact length. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)
variable (n : ℕ) (z : OriginalWordJunction q n)

theorem originalJunction_atom_product :
    Literal.prod (Literal.atom (k:=k) (q:=q) (q.src z.val.1) [z.val.1])
      (Literal.atom (q:=q) z.val.2.val.start z.val.2.val.arrows) =
    Literal.atom (q:=q) (originalJunctionEquiv q n z).val.start (originalJunctionEquiv q n z).val.arrows := by
  have h : q.dst z.val.1 = z.val.2.val.start := z.property
  have hc : q.Composable (q.src z.val.1) (z.val.1 :: z.val.2.val.arrows) :=
    (originalJunctionEquiv q n z).val.valid
  change Literal.prod (Literal.atom (k:=k) (q:=q) (q.src z.val.1) [z.val.1])
      (Literal.atom (q:=q) z.val.2.val.start z.val.2.val.arrows) =
    Literal.atom (q:=q) (q.src z.val.1) (z.val.1 :: z.val.2.val.arrows)
  rw [← h]
  exact Literal.atom_cons _ _ _ hc

theorem originalJunction_convolution_native_coefficient :
    Literal.prod (Literal.atom (k:=k) (q:=q) (q.src z.val.1) [z.val.1])
      (Literal.atom (q:=q) z.val.2.val.start z.val.2.val.arrows) =
      (fun p : q.Path => if h : p.arrows.length = n+1 then
        originalJunctionCoeffEquiv q n (Pi.single z (1 : k)) ⟨p,h⟩ else 0) := by
  rw [originalJunction_atom_product]
  funext p
  by_cases hp : p.arrows.length = n+1
  · rw [dif_pos hp, originalJunctionCoeffEquiv_native_test]
    have he := congrFun (Literal.atom_path (k:=k) (q:=q) (originalJunctionEquiv q n z).val) p
    rw [he]
    change (Pi.single (originalJunctionEquiv q n z).val (1 : k) : q.Path → k) p =
      Literal.test k I J q (originalJunctionEquiv q n z).val p
    by_cases h : p = (originalJunctionEquiv q n z).val
    · rw [h]
      simp [Literal.test]
    · simp [Literal.test, h]
  · rw [dif_neg hp]
    have hw : p.arrows ≠ (originalJunctionEquiv q n z).val.arrows :=
      fun h => hp ((congrArg List.length h).trans (originalJunctionEquiv q n z).property)
    simp [Literal.atom, hw]

#print axioms originalJunction_atom_product
#print axioms originalJunction_convolution_native_coefficient
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
