import HigherReconstruction.DiagonalActionsLinear

/-!
# The ordinary dg algebra B over k, with composed operators as product
-/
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
variable (b : I → P k I) {p q n : ℤ}

def ordinaryMul (e : p+q=n) :
    (ordinaryK b).X p →ₗ[k] (ordinaryK b).X q →ₗ[k] (ordinaryK b).X n where
  toFun x := {
    toFun y := ⟨x.val*y.val, e ▸ degree.mul x.property y.property⟩
    map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
    map_smul' c y := Subtype.ext (mul_smul_comm (MvPowerSeries.C c : P k I) x.val y.val) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (add_mul x.val y.val z.val)
  map_smul' c x := LinearMap.ext fun z =>
    Subtype.ext (smul_mul_assoc (MvPowerSeries.C c : P k I) x.val z.val)

theorem ordinaryMul_apply (e : p+q=n) (x : (ordinaryK b).X p) (y : (ordinaryK b).X q) :
    (ordinaryMul b e x y).val = x.val * y.val := rfl

def unitB : (ordinaryK b).X 0 := ⟨1,by
  intro i j
  rw [Module.End.one_apply,Module.Basis.repr_self,Finsupp.single_apply]
  split
  · next e => subst j; rw [zero_add,sub_self]; exact Mono.one
  · exact Mono.zero _⟩

def ordinarySource : Source.{u,max u v,0} k where
  Obj := Unit
  arrows _ _ := ordinaryK b
  unit _ := unitB b
  mul _ _ x y := ordinaryMul b rfl x y

theorem ordinary_leibniz (e : p+q=n) (x : (ordinaryK b).X p) (y : (ordinaryK b).X q) :
    (ordinaryK b).d n (ordinaryMul b e x y) =
    ordinaryMul b (show p+1+q=n+1 by omega) ((ordinaryK b).d p x) y +
    twist p (ordinaryMul b (show p+(q+1)=n+1 by omega) x ((ordinaryK b).d q y)) := by
  apply Subtype.ext
  change delta (D b) (x.val*y.val) = _
  rw [delta_mul,parity_twist p x.val x.property]
  unfold twist
  split
  · rfl
  · rfl

theorem ordinary_assoc {r t : ℤ} (e : p+q=n) (d : n+r=t)
    (x : (ordinaryK b).X p) (y : (ordinaryK b).X q) (z : (ordinaryK b).X r) :
    ordinaryMul b d (ordinaryMul b e x y) z =
    ordinaryMul b (show p+(q+r)=t by omega) x (ordinaryMul b rfl y z) :=
  Subtype.ext (mul_assoc x.val y.val z.val)

theorem ordinary_unit (x : (ordinaryK b).X p) :
    ordinaryMul b (zero_add p) (unitB b) x = x ∧ ordinaryMul b (add_zero p) x (unitB b) = x :=
  ⟨Subtype.ext (one_mul x.val),Subtype.ext (mul_one x.val)⟩

theorem ordinary_d_unit : (ordinaryK b).d 0 (unitB b) = 0 := by
  apply Subtype.ext
  change delta (D b) 1 = 0
  rw [delta_apply,map_one,one_mul,mul_one,sub_self]

#print axioms ordinarySource
#print axioms ordinary_leibniz
#print axioms ordinary_assoc
#print axioms ordinary_unit
#print axioms ordinary_d_unit
end
end HigherReconstruction.DiagonalOrdinary
