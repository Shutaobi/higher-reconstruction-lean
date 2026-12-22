import HigherReconstruction.DiagonalBRTVLiteralParitySplit31

/-! Glue the exact linear maps on the two original parity blocks into
one homogeneous literal matrix. No coordinates are dropped. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u
variable {B : Type u} [CommRing B] {Q T : Shape} {p q : ℤ}
variable (e : Q.part B 0 →ₗ[B] T.part B p) (o : Q.part B (-1) →ₗ[B] T.part B q)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def glueParityLinear31 : (Q.idx → B) →ₗ[B] (T.idx → B) :=
  ((T.part B p).subtype.comp (e.comp (Q.partProject31 0))) +
    ((T.part B q).subtype.comp (o.comp (Q.partProject31 (-1))))

theorem glueParityLinear_even31 (z : Q.part B 0) :
    glueParityLinear31 e o z.val = (e z).val := by
  change (e (Q.partProject31 0 z.val)).val + (o (Q.partProject31 (-1) z.val)).val = (e z).val
  rw [Q.partProject_self31 0 z,Q.partProject_cross31 (-1) 0 (by decide) z,map_zero]
  exact add_zero _

theorem glueParityLinear_odd31 (z : Q.part B (-1)) :
    glueParityLinear31 e o z.val = (o z).val := by
  change (e (Q.partProject31 0 z.val)).val + (o (Q.partProject31 (-1) z.val)).val = (o z).val
  rw [Q.partProject_cross31 0 (-1) (by decide) z,Q.partProject_self31 (-1) z,map_zero]
  exact zero_add _

def glueParityMatrix31 : Matrix T.idx Q.idx B := by
  classical
  exact LinearMap.toMatrix' (glueParityLinear31 e o)

theorem glueParityMatrix_eval31 (z : Q.idx → B) :
    (glueParityMatrix31 e o).mulVec z = glueParityLinear31 e o z := by
  classical
  exact LinearMap.toMatrix'_mulVec (glueParityLinear31 e o) z

private theorem parityColumn_mem31 [DecidableEq Q.idx] (a : ℤ) (j : Q.idx)
    (h : (a+Q.w j)%2=0) :
    (fun i : Q.idx => if i=j then (1:B) else 0) ∈ Q.part B a := by
  intro i hi
  have hij : i≠j := by
    intro eq
    subst i
    omega
  exact if_neg hij

/-- The original shape condition for any integer degree. We only use the
two congruences to choose the two actual target parity representatives. -/
def glueParityMatrixHom31 (n : ℤ) (he : p%2=n%2) (ho : q%2=((-1:ℤ)+n)%2) :
    Q.entries T B n := by
  classical
  refine ⟨glueParityMatrix31 e o,(Shape.parity Q T B (glueParityMatrix31 e o) n).2 ?_⟩
  intro i j hij
  change LinearMap.toMatrix' (glueParityLinear31 e o) i j = 0
  rw [LinearMap.toMatrix'_apply]
  by_cases hj : Q.w j%2=0
  · let z : Q.part B 0 := ⟨(fun a : Q.idx => if a=j then (1:B) else 0),parityColumn_mem31 0 j (by omega)⟩
    have hz : glueParityLinear31 e o z.val = (e z).val := glueParityLinear_even31 e o z
    change (glueParityLinear31 e o z.val) i = 0
    rw [congrFun hz i]
    exact (e z).property i (by omega)
  · let z : Q.part B (-1) := ⟨(fun a : Q.idx => if a=j then (1:B) else 0),parityColumn_mem31 (-1) j (by omega)⟩
    have hz : glueParityLinear31 e o z.val = (o z).val := glueParityLinear_odd31 e o z
    change (glueParityLinear31 e o z.val) i = 0
    rw [congrFun hz i]
    exact (o z).property i (by omega)

#print axioms glueParityLinear_even31
#print axioms glueParityLinear_odd31
#print axioms glueParityMatrix_eval31
#print axioms glueParityMatrixHom31
end HigherReconstruction.PointRecovery.Morita.Z2
end
