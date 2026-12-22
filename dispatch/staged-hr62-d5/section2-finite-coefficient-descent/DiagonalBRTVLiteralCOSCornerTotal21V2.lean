import HigherReconstruction.DiagonalDGA
import Mathlib.Algebra.DirectSum.Algebra

/-! Finite-support total algebra of the actual integer-graded target.
No completed product, no change of scalar field and no end replacement. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open scoped DirectSum
variable {k : Type} [Field k] (Y : DiagonalDGA.Algebra k)

private theorem cornerGradedEq21 {p q : ℤ} (h : p = q) {x : Y.c.X p} {y : Y.c.X q}
    (e : cast (congrArg Y.c.X h) x = y) :
    GradedMonoid.mk (A:=Y.c.X) p x = GradedMonoid.mk (A:=Y.c.X) q y := by
  cases h
  exact congrArg (GradedMonoid.mk (A:=Y.c.X) p) e

private theorem cornerCastMul21 {p q n : ℤ} (e : p + q = n)
    (x : Y.c.X p) (y : Y.c.X q) :
    cast (congrArg Y.c.X e) (Y.m rfl x y) = Y.m e x y := by
  subst n
  rfl

local instance cornerBaseOne21 : GradedMonoid.GOne Y.c.X := ⟨Y.u⟩
local instance cornerBaseMul21 : GradedMonoid.GMul Y.c.X :=
  ⟨fun {i j} x y => Y.m (show i+j = i+j from rfl) x y⟩

instance cornerGradedRing21 : DirectSum.GRing Y.c.X where
  one := Y.u
  mul {i j} x y := Y.m (show i+j = i+j from rfl) x y
  mul_zero x := map_zero _
  zero_mul {i j} y := by
    change Y.m (show i+j = i+j from rfl) 0 y = 0
    rw [map_zero,LinearMap.zero_apply]
  mul_add x y z := map_add _ _ _
  add_mul {i j} x y z := by
    change Y.m (show i+j = i+j from rfl) (x+y) z = _ 
    rw [map_add,LinearMap.add_apply]
  one_mul x := cornerGradedEq21 Y (zero_add x.1)
    ((cornerCastMul21 Y (zero_add x.1) Y.u x.2).trans (Y.unit x.2).1)
  mul_one x := cornerGradedEq21 Y (add_zero x.1)
    ((cornerCastMul21 Y (add_zero x.1) x.2 Y.u).trans (Y.unit x.2).2)
  mul_assoc x y z := cornerGradedEq21 Y (add_assoc x.1 y.1 z.1)
    ((cornerCastMul21 Y (add_assoc x.1 y.1 z.1) (Y.m rfl x.2 y.2) z.2).trans
      (Y.assoc rfl (add_assoc x.1 y.1 z.1) x.2 y.2 z.2))
  natCast n := n • Y.u
  natCast_zero := zero_smul ℕ _
  natCast_succ n := succ_nsmul _ _
  intCast z := z • Y.u
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

private theorem cornerScalarLeft21 (r : k) (x : GradedMonoid Y.c.X) :
    GradedMonoid.mk (A:=Y.c.X) 0 (r • Y.u) * x = r • x := by
  have e : GradedMonoid.mk (A:=Y.c.X) 0 (r • Y.u) * x =
      r • ((1 : GradedMonoid Y.c.X) * x) := by
    change GradedMonoid.mk (A:=Y.c.X) _ (Y.m rfl (r • Y.u) x.2) =
      GradedMonoid.mk (A:=Y.c.X) _ (r • Y.m rfl Y.u x.2)
    rw [map_smul,LinearMap.smul_apply]
  rw [e,one_mul]

private theorem cornerScalarRight21 (r : k) (x : GradedMonoid Y.c.X) :
    x * GradedMonoid.mk (A:=Y.c.X) 0 (r • Y.u) = r • x := by
  have e : x * GradedMonoid.mk (A:=Y.c.X) 0 (r • Y.u) =
      r • (x * (1 : GradedMonoid Y.c.X)) := by
    change GradedMonoid.mk (A:=Y.c.X) _ (Y.m rfl x.2 (r • Y.u)) =
      GradedMonoid.mk (A:=Y.c.X) _ (r • Y.m rfl x.2 Y.u)
    rw [map_smul]
  rw [e,mul_one]

instance cornerGradedAlgebra21 : DirectSum.GAlgebra k Y.c.X where
  toFun := (LinearMap.toSpanSingleton k _ Y.u).toAddMonoidHom
  map_one := one_smul k Y.u
  map_mul r s := by
    change GradedMonoid.mk (A:=Y.c.X) 0 ((r*s) • Y.u) =
      GradedMonoid.mk (A:=Y.c.X) 0 (Y.m rfl (r • Y.u) (s • Y.u))
    have e : Y.m (show (0:ℤ)+0=0 from rfl) Y.u Y.u = Y.u := (Y.unit Y.u).1
    simp only [map_smul,LinearMap.smul_apply,smul_smul]
    have h : (r*s) • Y.u = (s*r) • (Y.m (show (0:ℤ)+0=0 from rfl) Y.u Y.u) :=
      (congrArg (fun c : k => c • Y.u) (mul_comm r s)).trans
        (congrArg (fun z : Y.c.X 0 => (s*r) • z) e.symm)
    exact congrArg (GradedMonoid.mk (A:=Y.c.X) (0:ℤ)) h
  commutes r x := (cornerScalarLeft21 Y r x).trans (cornerScalarRight21 Y r x).symm
  smul_def r x := (cornerScalarLeft21 Y r x).symm

abbrev CornerTotal21 := ⨁ n : ℤ, Y.c.X n
abbrev cornerTag21 (n : ℤ) := DirectSum.lof k ℤ Y.c.X n

theorem cornerTag_unit21 : cornerTag21 Y 0 Y.u = (1 : CornerTotal21 Y) := rfl

theorem cornerTag_mul21 {p q n : ℤ} (e : p+q=n) (x : Y.c.X p) (y : Y.c.X q) :
    cornerTag21 Y p x * cornerTag21 Y q y = cornerTag21 Y n (Y.m e x y) := by
  subst n
  exact DirectSum.of_mul_of x y

theorem cornerTag_cast21 {p q : ℤ} (e : p=q) (x : Y.c.X p) :
    cornerTag21 Y q (cast (congrArg Y.c.X e) x) = cornerTag21 Y p x := by
  cases e
  rfl

#print axioms cornerGradedRing21
#print axioms cornerGradedAlgebra21
#print axioms cornerTag_unit21
#print axioms cornerTag_mul21
#print axioms cornerTag_cast21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
