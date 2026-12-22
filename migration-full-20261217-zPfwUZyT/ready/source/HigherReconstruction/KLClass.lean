import HigherReconstruction.KGEnd
import HigherReconstruction.HHPeriodFree

/-! H⁰ labels on the indexed DGA and its actual direct sum, functorial on strict dg arrows. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

attribute [local instance] ring alg

open DiagonalClasses

def cycleL (i : ℤ) : cycles A.c i →ₗ[k] At.cycles (W A) (d A) i :=
  ((put A i).comp (cycles A.c i).subtype).codRestrict _ fun x =>
    ⟨⟨x.val,rfl⟩,show d A (put A i x.val) = 0 by
      rw [d_put,show A.c.d i x.val = 0 from x.property,map_zero]⟩

def toClass (i : ℤ) : DiagonalClasses.H A.c i →ₗ[k] COS.H (dg A) i :=
  (exacts A.c i).mapQ (At.boundaries (W A) (d A) i) (cycleL A i) (by
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, i=n+1 := ⟨i-1,by omega⟩
    intro x hx
    obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=A.c) (n:=n) x.val).mp hx
    change (cycleL A (n+1) x).val ∈ (W A (n+1-1)).map (d A)
    rw [add_sub_cancel_right]
    refine ⟨put A n w,⟨w,rfl⟩,?_⟩
    change d A (put A n w) = put A (n+1) x.val
    rw [d_put,hw])

theorem toClass_cls (x : cycles A.c 0) :
    toClass A 0 (cls A.c 0 x) = Periodic.cls (dg A) 0 (cycleL A 0 x) := rfl

variable {A} {B : DiagonalDGA.Algebra.{u,u} k} {P : COS.AlgebraDG k}

theorem sheet_class (s : Sheet A P) (h : s.Test) (x : cycles A.c 0)
    (y : Periodic.Cy P 0) (e : s.a 0 x.val = y.val) :
    (s.edge h).equiv 0 (toClass A 0 (cls A.c 0 x)) = Periodic.cls P 0 y := by
  apply congrArg (Periodic.cls P 0)
  apply Subtype.ext
  change s.morph (put A 0 x.val) = _
  rw [s.on_put,e]

theorem arrow_class (f : Morphism (RingHom.id k) A B) (h : Quasi f.f)
    (x : DiagonalClasses.H A.c 0) :
    ((ofIndexed f).edge (indexed_test f h)).equiv 0 (toClass A 0 x) =
      toClass B 0 (onH (onChain f) 0 x) := by
  obtain ⟨x,rfl⟩ := (exacts A.c 0).mkQ_surjective x
  exact sheet_class (ofIndexed f) (indexed_test f h) x (cycleL B 0 (onCycles (onChain f) 0 x)) rfl

#print axioms toClass
#print axioms sheet_class
#print axioms arrow_class

end HigherReconstruction.PointRecovery.Morita.Assemble
