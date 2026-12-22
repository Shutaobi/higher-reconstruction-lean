import HigherReconstruction.JTInput
import HigherReconstruction.JTSingle

/-!
# Universal ordinary homomorphism to the weak-dual h-words

In degree zero the algebra map is exactly the specified chart. The
formal generator h goes to e⊗e. Both relations are proved in the
actual ordinary target ring before using the universal property.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

namespace Coeff
variable (c : Coeff I X S)
local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

open Ordinary Pieces.Products
omit [Algebra k R] [IsScalarTower k R Λ]

def injLinear : Λ →ₗ[k] S.adjoin.T :=
  (S.data.pointed.base.f.comp c.E.toLinearMap).codRestrict (span S.data.pointed.bar)
    (fun a => contains S.data.pointed.bar 0 (S.data.pointed.base.graded (c.grade a)))

def inj : Λ →ₐ[k] S.adjoin.T :=
  AlgHom.ofLinearMap c.injLinear
    (Subtype.ext (congrArg S.data.pointed.base.f c.one))
    (fun x y => Subtype.ext ((congrArg S.data.pointed.base.f (c.mul x y)).trans
      (S.data.pointed.base_mul (c.E x) (c.E y)).symm))

def generator (S : PC k) : S.adjoin.T :=
  ⟨S.data.pointed.h,contains S.data.pointed.bar (-1) S.data.pointed.h_grade⟩

theorem inj_val (a : Λ) : (c.inj a).val = S.data.pointed.base.f (c.E a) := rfl

theorem inj_grade (a : Λ) : c.inj a ∈ S.adjoin.gr.C 0 := S.data.pointed.base.graded (c.grade a)

theorem gen_grade (S : PC k) : generator S ∈ S.adjoin.gr.C (-1) :=
  S.data.pointed.h_grade

theorem inj_vertex : (c.inj X.e).val = S.data.pointed.eWord :=
  congrArg S.data.pointed.base.f c.vertex

theorem left_h : c.inj X.e * generator S = generator S := by
  apply Subtype.ext
  change S.data.pointed.products.prod (c.inj X.e).val S.data.pointed.h = S.data.pointed.h
  rw [c.inj_vertex,S.data.pointed.eh]

theorem right_h : generator S * c.inj X.e = generator S := by
  apply Subtype.ext
  change S.data.pointed.products.prod S.data.pointed.h (c.inj X.e).val = S.data.pointed.h
  rw [c.inj_vertex,S.data.pointed.he]

theorem diff_h : S.adjoin.gr.d (generator S) = c.inj X.e :=
  Subtype.ext (S.data.pointed.dh.trans c.inj_vertex.symm)

theorem diff_inj (a : Λ) : S.adjoin.gr.d (c.inj a) = 0 := by
  apply Subtype.ext
  change S.data.pointed.bar.d (S.data.pointed.base.f (c.E a)) = 0
  rw [← S.data.pointed.base.comm,(show Single S.space.data 0 from c.all_zero).d_zero,map_zero]

def eval : X.Q →ₐ[k] S.adjoin.T :=
  X.eval c.inj (generator S) c.left_h c.right_h

theorem eval_i (a : Λ) : c.eval (X.i a) = c.inj a := X.eval_i _ _ _ _ a

theorem eval_h : c.eval X.hc = generator S := X.eval_hc _ _ _ _

#print axioms eval
#print axioms diff_h
#print axioms diff_inj
end Coeff
end HigherReconstruction.PCDual.Joint
