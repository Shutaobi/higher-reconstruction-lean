import HigherReconstruction.HHSharpSquare

/-!
# The chosen basis presents the same graded algebra as an actual DGSide

The coordinate multiplication is defined, not assumed. Coordinates
are eliminated again in the weight and projection formulas.
-/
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

namespace Grading
variable (D : Grading k Q R)

def model : Model k D.Idx R where
  g := D.g
  u := D.unitIdx
  m := D.m
  proj := D.π.toLinearMap.comp D.basis.repr.symm.toLinearMap
  nonpos i := by unfold g;have := D.wt_nonpos i;omega
  grade := D.m_grade
  unitGrade := by rw [g,D.wt_unit];decide
  unitUnary := rfl
  unitLeft i := by
    rw [m,g,D.wt_unit,D.basis_unit,one_mul,D.basis.repr_self,
      show (0:ℤ)-1 = -1 from rfl,sign_neg_one,neg_one_smul]
  unitRight i := by rw [m,D.basis_unit,mul_one,D.basis.repr_self]
  unitHigher l _ h := D.m_other (by omega)
  projUnit := by
    change D.π (D.basis.repr.symm (Finsupp.single D.unitIdx 1)) = 1
    rw [D.basis_single,D.basis_unit,map_one]
  projGrade i h := by
    change D.π (D.basis.repr.symm (Finsupp.single i 1)) = 0
    rw [D.basis_single]
    apply D.kill (D.wt i) _ _ (D.basis_mem i)
    unfold g at h
    omega
  projUnary i := map_zero _
  projPair i j hi _ := by
    change D.π (D.basis.repr.symm (D.m [i,j])) =
      -(D.π (D.basis.repr.symm (Finsupp.single i 1)) *
        D.π (D.basis.repr.symm (Finsupp.single j 1)))
    rw [D.binary,hi,sign_neg_one,neg_one_smul,map_neg,map_mul,D.basis_single,D.basis_single]
  square := D.square

def side : DGSide D.model Q where
  unsuspend := D.basis.repr.symm
  π := D.π
  proj _ := rfl
  one := (D.basis_single _).trans D.basis_unit
  binary i j := by
    change D.basis.repr.symm (D.m [i,j]) = koszulSign k (D.g i) •
      (D.basis.repr.symm (Finsupp.single i 1) * D.basis.repr.symm (Finsupp.single j 1))
    rw [D.binary,D.basis_single,D.basis_single]
  higher _ h := D.m_other (by omega)

theorem atom (i : D.Idx) : D.side.unsuspend (Finsupp.single i 1) = D.basis i :=
  D.basis_single i

theorem model_g (i : D.Idx) : D.model.g i+1 = D.wt i := sub_add_cancel _ _

theorem weight_eq (i : ℤ) : D.side.weight i = D.W i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,rfl⟩
    rw [← h,D.model_g,D.atom]
    exact D.basis_mem j
  · intro x hx
    rw [← D.basis.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
    have e := D.side.atom_weight j
    rw [D.model_g,D.support_of_mem hx hj,D.atom] at e
    exact e

theorem zero : D.side.dQ = 0 := by
  apply dg_ext D.side
  intro i
  rw [DGSide.dQ_apply,Model.d₁,unary_single]
  change -D.side.unsuspend (D.m [i]) = 0
  rw [m_one,map_zero,neg_zero]

end Grading

end HigherReconstruction.HHSharp
