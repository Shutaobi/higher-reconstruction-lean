import HigherReconstruction.DiagonalGroundAlgebra

/-! # The actual unital structure map from the ground dg algebra -/
namespace HigherReconstruction.DiagonalDGA.Ground
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {n q t : ℤ}
variable (A : Algebra.{u,max u v} k)

def includeAt (n : ℤ) :
    (fieldDGA.{u,v} k).c.X n →ₗ[k] (DiagonalTensor.forget (RingHom.id k) A.c).X n := by
  by_cases h : n=0
  · subst n
    exact {
      toFun x := x.val.down • A.u
      map_add' x y := add_smul x.val.down y.val.down A.u
      map_smul' c x := mul_smul c x.val.down A.u }
  · exact 0

theorem includeAt_zero (x : (fieldDGA.{u,v} k).c.X 0) :
    includeAt A 0 x = x.val.down • A.u := by
  simp only [includeAt]
  rfl

theorem includeAt_mul (e : n+q=t) (x : (fieldDGA.{u,v} k).c.X n)
    (y : (fieldDGA.{u,v} k).c.X q) :
    includeAt A t ((fieldDGA.{u,v} k).m e x y) = A.m e (includeAt A n x) (includeAt A q y) := by
  by_cases hn : n=0
  · subst n
    by_cases hq : q=0
    · subst q
      obtain rfl : 0=t := by omega
      rw [includeAt_zero,includeAt_zero,includeAt_zero]
      change (x.val.down * y.val.down) • A.u =
        A.m e (x.val.down • A.u) (y.val.down • A.u)
      rw [map_smul (A.m e),LinearMap.smul_apply,map_smul,(A.unit A.u).1,mul_smul]
    · rw [of_degree k y hq,map_zero,map_zero,map_zero]
      exact (map_zero (A.m e (includeAt A 0 x))).symm
  · rw [of_degree k x hn,map_zero,LinearMap.zero_apply,map_zero,map_zero]
    exact ((congrArg (fun z => z (includeAt A q y)) (map_zero (A.m e)))).symm

def structureMap : Morphism (RingHom.id k) (fieldDGA.{u,v} k) A where
  f := {
    app := includeAt A
    comm n x := by
      change A.c.d n (includeAt A n x) = includeAt A (n+1) 0
      rw [map_zero]
      by_cases h : n=0
      · subst n
        rw [includeAt_zero,map_smul,A.du,smul_zero]
      · rw [of_degree k x h,map_zero]
        exact map_zero (A.c.d n) }
  one := by
    rw [includeAt_zero]
    exact one_smul k A.u
  mul := includeAt_mul A

#print axioms includeAt_mul
#print axioms structureMap
end
end HigherReconstruction.DiagonalDGA.Ground
