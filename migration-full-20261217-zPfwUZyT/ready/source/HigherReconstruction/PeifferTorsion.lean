import HigherReconstruction.PeifferBoundedSeries
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Intrinsic two-sided finite part and the regular reduced parameter -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra (O k) A]


def torsion (k A : Type u) [Field k] [Ring A] [Algebra (O k) A] : Ideal A where
  carrier := {x | ∃ n : ℕ, (X : O k)^n • x = 0}
  zero_mem' := ⟨0,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨i+j,?_⟩
    rw [smul_add,pow_add,mul_smul,mul_smul,hj,smul_zero,add_zero,smul_comm,hi,smul_zero]
  smul_mem' := by
    rintro a x ⟨i,hi⟩
    exact ⟨i,by rw [smul_eq_mul,← mul_smul_comm,hi,mul_zero]⟩

instance two : (torsion k A).IsTwoSided where
  mul_mem_of_left := by
    rintro a b ⟨i,hi⟩
    exact ⟨i,by rw [← smul_mul_assoc,hi,zero_mul]⟩

abbrev Red (k A : Type u) [Field k] [Ring A] [Algebra (O k) A] := A ⧸ torsion k A

theorem qzero (x : A) :
    Ideal.Quotient.mk (torsion k A) x = 0 ↔ ∃ n : ℕ, (X : O k)^n • x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem regularX (x : Red k A) (h : (X : O k) • x = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply (qzero a).mpr
  have e : Ideal.Quotient.mk (torsion k A) ((X : O k) • a) = 0 :=
    (map_smul (Ideal.Quotient.mkₐ (O k) (torsion k A)) X a).trans h
  obtain ⟨n,hn⟩ := (qzero _).mp e
  exact ⟨n+1,by rw [pow_succ,mul_smul,hn]⟩

theorem separated_red [IsNoetherian (O k) A] (sep : Separated k A) :
    Separated k (Red k A) := by
  obtain ⟨j,hj⟩ := uniform (k:=k) (M:=A)
  intro u hu
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
  apply (qzero a).mpr
  refine ⟨j,sep _ ?_⟩
  intro n
  obtain ⟨v,hv⟩ := hu n
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective v
  let q := Ideal.Quotient.mkₐ (O k) (torsion k A)
  have e : q (a - (X : O k)^n • c) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    exact hv
  have t := hj _ ((qzero _).mp e)
  rw [smul_sub,sub_eq_zero,smul_comm (X^j : O k) (X^n : O k)] at t
  exact ⟨_,t⟩

variable [Algebra k A] [IsScalarTower k (O k) A]

theorem small [IsNoetherian (O k) A] :
    Module.Finite k (LinearMap.ker (Ideal.Quotient.mkₐ k (torsion k A)).toLinearMap) := by
  have e : LinearMap.ker (Ideal.Quotient.mkₐ k (torsion k A)).toLinearMap =
      (torsion k A).restrictScalars k := by
    ext x
    exact (Ideal.Quotient.eq_zero_iff_mem (I:=torsion k A))
  rw [e]
  obtain ⟨j,hj⟩ := uniform (k:=k) (M:=A)
  let V : Submodule (O k) A := (torsion k A).restrictScalars (O k)
  have hh : ∀ v : V, (X : O k)^j • v = 0 := fun v => Subtype.ext (hj v.val v.property)
  exact bounded_finite (M:=V) j hh

theorem red_closed [Module.Finite k (A ⧸ atX k A)] :
    Module.Finite k (Red k A ⧸ atX k (Red k A)) := by
  let q := Ideal.Quotient.mkₐ k (torsion k A)
  let π := (atX k (Red k A)).mkQ
  let h : A →ₗ[k] (Red k A ⧸ atX k (Red k A)) := π.comp q.toLinearMap
  have hz : atX k A ≤ LinearMap.ker h := by
    rintro _ ⟨a,rfl⟩
    change π (q ((X : O k) • a)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨q a,(map_smul (Ideal.Quotient.mkₐ (O k) (torsion k A)) X a).symm⟩
  apply Module.Finite.of_surjective ((atX k A).liftQ h hz)
  intro x
  obtain ⟨z,rfl⟩ := (atX k (Red k A)).mkQ_surjective x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨(atX k A).mkQ a,rfl⟩

#print axioms regularX
#print axioms separated_red
#print axioms small
#print axioms red_closed
end HigherReconstruction.ResidueDual.Series

