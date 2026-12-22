import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroAug21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroCap21

/-! Extend the original nil coefficient on the same unquotiented
arity-zero direct sum: apply that coefficient in the middle and
evaluate the two original exterior actions. A degree q crosses
only the left exterior, giving (-1)^(q*leftDegree). The section
reads the original nil coefficient back. This is not a chain
comparison or a full bar bimodule equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def NativeKellerMixedBarZeroIndex21.raiseCochainDegree {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (q : ℤ) :
    NativeKellerMixedBarZeroIndex21 S T (n+q) :=
  ⟨i.cutA,i.cutB,i.leftDegree,i.middleDegree+q,i.rightDegree,i.innerDegree+q,
    by have h := i.inner_eq; omega,by have h := i.outer_eq; omega⟩

private def nativeKellerMixedBarZeroCochainPut21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroCell21 F a b n i →ₗ[k] NativeKellerMixedBarZero21 F a b (n+q) :=
  (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+q))
    (NativeKellerMixedBarZeroCell21 F a b (n+q)) (i.raiseCochainDegree q)).comp
    (TensorProduct.map LinearMap.id
      (TensorProduct.map (nativeKellerMixedBarZeroCap21 F i.cutA i.cutB q C i.middleDegree) LinearMap.id))

private theorem nativeKellerMixedBarZeroCochainPut_pure21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (u : (L.hom i.cutA a).X i.leftDegree) (z : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (v : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroCochainPut21 F a b q C n i (u ⊗ₜ[k] (z ⊗ₜ[k] v)) =
      nativeKellerMixedBarZeroPure21 F a b (n+q) (i.raiseCochainDegree q) u
        (nativeKellerMixedBarZeroCap21 F i.cutA i.cutB q C i.middleDegree z) v := by
  change (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+q))
      (NativeKellerMixedBarZeroCell21 F a b (n+q)) (i.raiseCochainDegree q))
        (TensorProduct.map LinearMap.id
          (TensorProduct.map (nativeKellerMixedBarZeroCap21 F i.cutA i.cutB q C i.middleDegree) LinearMap.id)
          (u ⊗ₜ[k] (z ⊗ₜ[k] v))) = _
  simp only [TensorProduct.map_tmul,LinearMap.id_apply,nativeKellerMixedBarZeroPure21]

def nativeKellerMixedBarZeroCochainEval21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) (n : ℤ) :
    NativeKellerMixedBarZero21 F a b n →ₗ[k] (M.hom b (F.obj a)).X (n+q) :=
  DirectSum.toModule k (NativeKellerMixedBarZeroIndex21 S T n) ((M.hom b (F.obj a)).X (n+q))
    (fun i => twist (q*i.leftDegree)
      ((nativeKellerMixedBarZeroAug21 F a b (n+q)).comp
        (nativeKellerMixedBarZeroCochainPut21 F a b q C n i)))

theorem nativeKellerMixedBarZeroCochainEval_pure21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (u : (L.hom i.cutA a).X i.leftDegree) (z : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (v : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroCochainEval21 F a b q C n (nativeKellerMixedBarZeroPure21 F a b n i u z v) =
      twist (q*i.leftDegree) (nativeKellerMixedBarZeroAug21 F a b (n+q)
        (nativeKellerMixedBarZeroPure21 F a b (n+q) (i.raiseCochainDegree q) u
          (nativeKellerMixedBarZeroCap21 F i.cutA i.cutB q C i.middleDegree z) v)) := by
  simp only [nativeKellerMixedBarZeroCochainEval21,nativeKellerMixedBarZeroPure21,DirectSum.toModule_lof]
  have h := nativeKellerMixedBarZeroCochainPut_pure21 F a b q C n i u z v
  by_cases e : (q*i.leftDegree)%2=0
  · simpa only [twist,if_pos e,LinearMap.comp_apply] using
      congrArg (nativeKellerMixedBarZeroAug21 F a b (n+q)) h
  · simpa only [twist,if_neg e,LinearMap.neg_apply,LinearMap.comp_apply] using
      congrArg (fun x => -nativeKellerMixedBarZeroAug21 F a b (n+q) x) h

theorem nativeKellerMixedBarZeroCochainEval_section21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) (n : ℤ) (z : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarZeroCochainEval21 F a b q C n (nativeKellerMixedBarZeroSection21 F a b n z) =
      nativeKellerMixedBarZeroCap21 F a b q C n z := by
  rw [nativeKellerMixedBarZeroSection_pure21,nativeKellerMixedBarZeroCochainEval_pure21]
  change twist (q*0) (nativeKellerMixedBarZeroAug21 F a b (n+q)
    (nativeKellerMixedBarZeroPure21 F a b (n+q) (nativeKellerMixedBarZeroUnitIndex21 a b (n+q))
      (L.id a) (nativeKellerMixedBarZeroCap21 F a b q C n z) (M.id b))) = _
  rw [mul_zero]
  simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
  rw [← nativeKellerMixedBarZeroSection_pure21,nativeKellerMixedBarZeroAug_section21]

#print axioms nativeKellerMixedBarZeroCochainEval21
#print axioms nativeKellerMixedBarZeroCochainEval_pure21
#print axioms nativeKellerMixedBarZeroCochainEval_section21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
