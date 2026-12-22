import HigherReconstruction.DiagonalWalkFiniteMatrixAlgebra31

/-! The diagonal family is the value of the zero-arity cochain, not a
single corner. Its products with a literal incoming/outgoing arrow select
exactly the native relevant endpoint. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalWeights
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable (L : Table.{u,v,w} k S)
variable {p q n : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

omit [Fintype S] in
theorem matrixD31_diag (f : ∀ a : S, (L.hom a a).X p) :
    matrixD31 L p (matrixDiag31 L f) = matrixDiag31 L (fun a => (L.hom a a).d p (f a)) := by
  funext x y
  rw [matrixD31_apply]
  by_cases h : x=y
  · subst y
    rw [matrixDiag31_self,matrixDiag31_self]
  · rw [matrixDiag31_off L _ h,map_zero,matrixDiag31_off L _ h]

omit [Fintype S] in
theorem matrixTwist31_slot (i : ℤ) (x y : S) (f : (L.hom x y).X p) :
    twist i (matrixSlot31 L x y p f) = matrixSlot31 L x y p (twist i f) :=
  (twist_map (matrixSlot31 L x y p) i f).symm

theorem matrixMul31_diag_slot (e : p+q=n) {x y : S}
    (f : ∀ a : S, (L.hom a a).X p) (g : (L.hom x y).X q) :
    matrixMul31 L e (matrixDiag31 L f) (matrixSlot31 L x y q g) =
      matrixSlot31 L x y n (L.m e (f y) g) := by
  funext a c
  rw [matrixMul31_apply]
  by_cases ha : a=x
  · subst a
    by_cases hc : c=y
    · subst c
      rw [matrixSlot31_self,Finset.sum_eq_single y]
      · rw [matrixDiag31_self,matrixSlot31_self]
      · intro b _ hb
        rw [matrixDiag31_off L _ hb,map_zero,LinearMap.zero_apply]
      · simp
    · rw [matrixSlot31_elseRight L _ _ _ _ _ _ hc]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : b=y
      · subst b
        rw [matrixDiag31_off L _ (Ne.symm hc),map_zero,LinearMap.zero_apply]
      · rw [matrixSlot31_elseRight L _ _ _ _ _ _ hb,map_zero]
  · rw [matrixSlot31_elseLeft L _ _ _ _ _ _ ha]
    apply Finset.sum_eq_zero
    intro b _
    rw [matrixSlot31_elseLeft L _ _ _ _ _ _ ha,map_zero]

theorem matrixMul31_slot_diag (e : p+q=n) {x y : S}
    (f : (L.hom x y).X p) (g : ∀ a : S, (L.hom a a).X q) :
    matrixMul31 L e (matrixSlot31 L x y p f) (matrixDiag31 L g) =
      matrixSlot31 L x y n (L.m e f (g x)) := by
  funext a c
  rw [matrixMul31_apply]
  by_cases hc : c=y
  · subst c
    by_cases ha : a=x
    · subst a
      rw [matrixSlot31_self,Finset.sum_eq_single x]
      · rw [matrixSlot31_self,matrixDiag31_self]
      · intro b _ hb
        rw [matrixSlot31_elseLeft L _ _ _ _ _ _ hb,map_zero,LinearMap.zero_apply]
      · simp
    · rw [matrixSlot31_elseLeft L _ _ _ _ _ _ ha]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : b=x
      · subst b
        rw [matrixDiag31_off L _ ha,map_zero]
      · rw [matrixSlot31_elseLeft L _ _ _ _ _ _ hb,map_zero,LinearMap.zero_apply]
  · rw [matrixSlot31_elseRight L _ _ _ _ _ _ hc]
    apply Finset.sum_eq_zero
    intro b _
    rw [matrixSlot31_elseRight L _ _ _ _ _ _ hc,map_zero,LinearMap.zero_apply]

#print axioms matrixD31_diag
#print axioms matrixTwist31_slot
#print axioms matrixMul31_diag_slot
#print axioms matrixMul31_slot_diag
end HigherReconstruction.PointRecovery.Morita.Table
end
