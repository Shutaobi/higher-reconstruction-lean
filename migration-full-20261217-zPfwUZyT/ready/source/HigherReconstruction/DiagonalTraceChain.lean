import HigherReconstruction.DiagonalOrdinarySides
import HigherReconstruction.DiagonalTracePairing

/-!
# The signed evaluation identifies Hom_S(Y,T) with the ordinary B as complexes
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
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)

abbrev Edual := hom (pair (embed_split hb)) (scalarTarget (embedPotential F))

theorem encode_wt (n : ℤ) (x : (B b).X n) :
    pairing x.val ∈ homPart (pair (embed_split hb)) (scalarTarget (embedPotential F)) n := by
  intro m y hy
  rw [pair_apply]
  change Mono (m+n) _
  rw [add_comm m n]
  exact str_wt (degree.mul x.property (red_wt hy))

theorem decode_wt (n : ℤ) (f : (Edual hb).X n) : wt n (decode f.val) := by
  intro i j
  let A := DiagonalPoint.pairFrame (embed_split hb)
  have h : units (S k I) I (j,i) ∈ (pair (embed_split hb)).part (-(len I j - len I i)) := by
    rw [A.grade]
    exact basis_mem A.b A.w (j,i)
  have hd := f.property _ _ h
  change Mono (-(len I j - len I i)+n) (f.val _) at hd
  change Mono (n+len I i-len I j) (coeffs (decode f.val) i j)
  rw [decode_coeffs,show n+len I i-len I j= -(len I j-len I i)+n by omega]
  unfold twist
  split
  · exact hd
  · exact hd.neg

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 80000 in
def traceEquiv (n : ℤ) : (B b).X n ≃ₗ[Coeff k I] (Edual hb).X n where
  toFun x := ⟨pairing x.val,encode_wt hb n x⟩
  invFun f := ⟨decode f.val,decode_wt hb n f⟩
  left_inv x := Subtype.ext (decode_pair x.val)
  right_inv f := Subtype.ext (pair_decode f.val)
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change str _ _ ((x.val + y.val) * red k I f) = _ + _
    rw [add_mul,map_add]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change str _ _ ((baseSpec a • x.val) * red k I f) = a • str _ _ (x.val * red k I f)
    rw [← IsScalarTower.algebraMap_smul (Target k I) (baseSpec a),smul_mul_assoc,map_smul,
      smul_Base,specialize_put,smul_eq_mul]
    rfl

omit [CharZero k] in
theorem trace_mixed (n : ℤ) (x : (B b).X n) (y : ordinary k I) :
    str _ _ (x.val * (parity y * D b)) = twist n (str _ _ ((D b * x.val) * y)) := by
  rw [← mul_assoc,str_cyclic,map_mul parity,parity_twice,parity_twist n x.val x.property]
  unfold twist
  split
  · rw [mul_assoc]
  · have h : (D b * (-x.val * y)) = -(D b * x.val * y) := by
      apply LinearMap.ext
      intro z
      simp [Module.End.mul_apply]
    rw [h,map_neg]

set_option synthInstance.maxHeartbeats 110000 in
set_option maxHeartbeats 700000 in
theorem trace_comm (n : ℤ) (x : (B b).X n) :
    (Edual hb).d n (traceEquiv hb n x) = traceEquiv hb (n+1) ((B b).d n x) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  rw [hom_apply]
  change 0 - twist n (pairing x.val
    (mixed (point (fun i => embedPotential (b i)) z 1)
      (point (fun i => embedPotential (b i)) y ratio) f)) =
    pairing (((B b).d n x).val) f
  rw [pair_apply,mixed_apply,(red k I).map_sub,(red k I).map_mul,(red k I).map_mul,Side.red_first,Side.red_second,
    show red k I (parity f) = parity (red k I f) from change_parity specialize f,
    mul_sub,map_sub,trace_mixed n x,pair_apply,d_apply,sub_mul,map_sub]
  unfold twist
  have neg_op (a b : ordinary k I) : (-a)*b = -(a*b) :=
    LinearMap.ext (fun _ => rfl)
  split <;> simp only [neg_op,map_neg,mul_assoc] <;> abel

set_option maxHeartbeats 380000 in
def encode : Chain (B b) (Edual hb) where
  app n := (traceEquiv hb n).toLinearMap
  comm := trace_comm hb

#print axioms traceEquiv
#print axioms trace_comm
#print axioms encode
end
end HigherReconstruction.DiagonalOrdinary
