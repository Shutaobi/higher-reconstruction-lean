import HigherReconstruction.PeifferDimensionCriterion

/-! # T-linear comparison with the quotient of a stable endomorphism algebra

Define the finite-length ideal prior to choosing a parameter. Transport
an independently computed T-compatible k-isomorphism B→A to the chosen
parameter reduction. This comparison controls both scalar and algebra
actions, including all finite-length elements on the IW dual side.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open IsLocalRing ResidueDual ResidueDual.Series
universe u
variable {k T A B : Type u} [Field k] [CommRing T] [Algebra k T] [IsLocalRing T]
           [Ring A] [Algebra k A] [Algebra T A] [IsScalarTower k T A]
           [Ring B] [Algebra k B] [Algebra T B]


def smallIdeal (T B : Type u) [CommRing T] [IsLocalRing T] [Ring B] [Algebra T B] : Ideal B where
  carrier := {x | ∃ n : ℕ, Matlis.Killed ((maximalIdeal T)^n) x}
  zero_mem' := ⟨0,fun _ _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    refine ⟨n+m,fun a ha => ?_⟩
    rw [smul_add,h a (Ideal.pow_le_pow_right (Nat.le_add_right _ _) ha),
      g a (Ideal.pow_le_pow_right (Nat.le_add_left _ _) ha),add_zero]
  smul_mem' := by
    rintro x y ⟨n,h⟩
    exact ⟨n,fun a ha => by rw [smul_eq_mul,← mul_smul_comm,h a ha,mul_zero]⟩

instance : (smallIdeal T B).IsTwoSided where
  mul_mem_of_left := by
    rintro x y ⟨n,h⟩
    exact ⟨n,fun a ha => by rw [← smul_mul_assoc,h a ha,zero_mul]⟩

abbrev Clean (T B : Type u) [CommRing T] [IsLocalRing T] [Ring B] [Algebra T B] :=
  B ⧸ smallIdeal T B

namespace Clean
variable [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T] [Module.Finite T A]
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (dim : DimOne (supportIdeal T A))

def base : Algebra T (chosen res dim).R := by
  let t := chooseParameter res dim
  letI := t.closed
  letI := parameterAlgebra k A t.ht
  exact inferInstanceAs (Algebra T (Red k A))

attribute [local instance] base

theorem projection_smul (a : T) (x : A) :
    (chosen res dim).chart.q (a • x) = a • (chosen res dim).chart.q x := by
  let t := chooseParameter res dim
  letI := t.closed
  letI := parameterAlgebra k A t.ht
  exact map_smul (Ideal.Quotient.mkₐ T (torsion k A)) a x

theorem projection_zero (x : A) :
    (chosen res dim).chart.q x = 0 ↔ x ∈ smallIdeal T A := by
  let t := chooseParameter res dim
  letI := t.closed
  exact Series.kernel_iff t.ht x

variable (e : B ≃ₐ[k] A) (linear : ∀ a : T, ∀ x : B, e (a • x) = a • e x)
include linear

theorem ker (x : B) : (chosen res dim).chart.q (e x) = 0 ↔ x ∈ smallIdeal T B := by
  rw [projection_zero]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,fun a ha => e.injective (by rw [linear,h a ha,map_zero])⟩
  · rintro ⟨n,h⟩
    exact ⟨n,fun a ha => by rw [← linear,h a ha,map_zero]⟩

def equiv (linear : ∀ a : T, ∀ x : B, e (a • x) = a • e x) :
    Clean T B ≃ₐ[k] (chosen res dim).R := by
  let L := Ideal.Quotient.liftₐ (smallIdeal T B)
    ((chosen res dim).chart.q.comp e.toAlgHom) (fun x => (ker res dim e linear x).mpr)
  refine AlgEquiv.ofBijective L ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ker res dim e linear a).mp hx)
  · intro y
    obtain ⟨x,rfl⟩ := (chosen res dim).chart.onto y
    obtain ⟨a,rfl⟩ := e.surjective x
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩

theorem equiv_mk (x : B) :
    equiv res dim e linear (Ideal.Quotient.mk (smallIdeal T B) x) =
      (chosen res dim).chart.q (e x) := rfl

theorem equiv_smul (a : T) (x : Clean T B) :
    equiv res dim e linear (a • x) = a • equiv res dim e linear x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  change equiv res dim e linear (Ideal.Quotient.mk (smallIdeal T B) (a • y)) = _
  exact (congrArg (chosen res dim).chart.q (linear a y)).trans (projection_smul res dim a (e y))

#print axioms ker
#print axioms equiv_smul
end Clean
end HigherReconstruction.FiniteQuotient

