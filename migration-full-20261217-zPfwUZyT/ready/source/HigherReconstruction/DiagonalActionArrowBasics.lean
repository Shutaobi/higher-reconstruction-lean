import HigherReconstruction.DiagonalActionAbsolute
import HigherReconstruction.DiagonalActionComposition
import HigherReconstruction.DiagonalDGAStar

/-! # The arrow y⊗1 in the genuine absolute enveloping dg algebra -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalAction
variable {n : ℤ}

variable {m t : ℤ}

abbrev hmul (b : I → P k I) {n m : ℤ} :=
  (ordinaryAlgebra b).classMul (p:=n) (q:=m)

abbrev cmul (b : I → P k I) {n m : ℤ} :=
  (ordinaryAlgebra b).cycleMul (p:=n) (q:=m) rfl

omit [CharZero k] in
theorem hmul_cls (x : cycles (ordinaryK b) n) (y : cycles (ordinaryK b) m) :
    hmul b (n:=n) (m:=m) (cls (ordinaryK b) n x) (cls (ordinaryK b) m y) =
      cls (ordinaryK b) (n+m) (cmul b (n:=n) (m:=m) x y) :=
  (ordinaryAlgebra b).classMul_cls x y

def pureCycleRight {k : Type*} [Field k] {C D : Cochain.{_,v} k}
    (y : cycles C m) (z : cycles D 0) : cycles (total C D) m := by
  let i : Place m := ⟨m,0,add_zero m⟩
  have hy : C.d i.p y.val = 0 := y.property
  have hz : D.d i.q z.val = 0 := z.property
  refine ⟨DiagonalTensor.pure C D i y.val z.val,?_⟩
  change diff C D m (DiagonalTensor.pure C D i y.val z.val) = 0
  rw [diff_pure,hy,hz,map_zero,LinearMap.zero_apply,map_zero,twist_zero,zero_add]

theorem byArrow_val {Λ : Type*} [CommRing Λ] {Q : Source.{_,v,0} Λ}
    {M : ModuleR Q} {X : Q.Obj}
    (e : n+m=t) (x : cycles (M.c X) n) (s : cycles (Q.arrows X X) m) :
    (byArrow (X:=X) (M:=M) e x s).val = M.act n m t e s.val x.val := rfl

theorem pureCycleRight_val {k : Type*} [Field k] {C D : Cochain.{_,v} k}
    (y : cycles C m) (z : cycles D 0) :
    (pureCycleRight y z).val = DiagonalTensor.pure C D ⟨m,0,add_zero m⟩ y.val z.val := rfl

def arrow (y : cycles (ordinaryK b) m) : cycles (absolute b) m :=
  pureCycleRight (D := ordinaryK b) y ⟨unitB b,ordinary_d_unit b⟩

def asFlat (x : cycles (ordinaryK b) n) : cycles (flatB b) n :=
  ⟨x.val,show (flatB b).d n x.val = 0 from (show (ordinaryK b).d n x.val = 0 from x.property)⟩

theorem action_simple_right (q : ℤ) (d : m+0=q) (e : n+q=t)
    (x : (ordinaryK b).X n) (y : (ordinaryK b).X m) :
    ((diagonalModule hb).act (X := ()) (Y := ()) n q t e
      (simple b ⟨m,0,d⟩ y (unitB b)) x).val = x.val*y.val := by
  cases d
  cases e
  have h := diagonal_action hb n m 0 x y (unitB b)
  rw [sign_apply,if_pos (by decide : (0:ℤ)%2=0)] at h
  exact h.trans (one_mul (x.val*y.val))


omit [CharZero k] in
theorem arrow_val (y : cycles (ordinaryK b) m) :
    (arrow (b:=b) y).val = DiagonalTensor.pure (ordinaryK b) (ordinaryK b) (n:=m) ⟨m,0,add_zero m⟩ y.val (unitB b) :=
  pureCycleRight_val (C:=ordinaryK b) (D := ordinaryK b) (m:=m) y ⟨unitB b,ordinary_d_unit b⟩


#print axioms hmul_cls
#print axioms action_simple_right
#print axioms arrow_val
end
end HigherReconstruction.DiagonalOrdinary
