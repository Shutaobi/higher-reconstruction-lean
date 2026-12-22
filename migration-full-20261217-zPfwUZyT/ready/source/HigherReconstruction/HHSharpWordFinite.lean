import HigherReconstruction.HHSharpWords

/-! # Degreewise finiteness is automatic for finitely many negative generators. -/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

namespace TensorWords
variable (k I) (g : I → ℤ) (neg : ∀ i, g i ≤ -1)

theorem lists_finite [Finite I] (n : ℕ) : {l : List I | l.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([]:List I)).subset
    intro l hl
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  | succ n ih =>
    let f : I × List I → List I := fun p => p.1 :: p.2
    have fin := (((Set.finite_univ (α:=I)).prod ih).image f).insert []
    apply fin.subset
    intro l hl
    cases l with
    | nil => exact Set.mem_insert _ _
    | cons i l =>
      change l.length+1 ≤ n+1 at hl
      exact Set.mem_insert_of_mem _ ⟨(i,l),⟨Set.mem_univ _,Nat.le_of_succ_le_succ hl⟩,rfl⟩

include neg in
theorem finite_degree [Finite I] (i : ℤ) :
    {w : FreeMonoid I | degree g (FreeMonoid.toList w) = i}.Finite := by
  apply ((lists_finite I (-i).toNat).image FreeMonoid.ofList).subset
  intro w h
  change degree g (FreeMonoid.toList w) = i at h
  have e := degree_le_length g neg (FreeMonoid.toList w)
  exact ⟨FreeMonoid.toList w,show (FreeMonoid.toList w).length ≤ (-i).toNat by omega,rfl⟩

theorem finite_layer [Finite I] (i : ℤ) :
    Module.Finite k ((graded k I g neg).W i) := by
  let t := {w : FreeMonoid I | degree g (FreeMonoid.toList w) = i}
  letI : Finite t := finite_degree I g neg i
  let e := Finsupp.supportedEquivFinsupp (R:=k) (M:=k) t
  exact Module.Finite.equiv e.symm

theorem letter_exists (a : I) :
    ∃ x ∈ (graded k I g neg).W (g a), x ≠ 0 := by
  refine ⟨word [a],?_,?_⟩
  · show word (k:=k) [a] ∈ Homogeneous k g (g a)
    simpa [degree] using word_grade (k:=k) g [a]
  · classical
    intro h
    have e := congrArg (coeff [a]) h
    rw [map_zero,coeff_word,if_pos rfl] at e
    exact one_ne_zero e

end TensorWords

end HigherReconstruction.HHSharp
