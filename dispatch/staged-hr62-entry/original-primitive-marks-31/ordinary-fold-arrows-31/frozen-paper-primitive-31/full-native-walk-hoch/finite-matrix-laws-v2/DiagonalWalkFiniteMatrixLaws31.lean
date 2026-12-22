import HigherReconstruction.DiagonalWalkFiniteMatrixMul31

/-! Associativity and Leibniz for the actual finite matrix product follow
by the finite middle-label sums and the corresponding original Table
laws with the original Koszul twist. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalWeights
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S]
variable (L : Table.{u,v,w} k S)
variable {p q r n t : ℤ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 125000

theorem matrixAssoc31 (e : p+q=n) (h : n+r=t)
    (f : MatrixDegree31 L p) (g : MatrixDegree31 L q) (u : MatrixDegree31 L r) :
    matrixMul31 L h (matrixMul31 L e f g) u =
      matrixMul31 L (show p+(q+r)=t by omega) f (matrixMul31 L rfl g u) := by
  let eh : p+(q+r)=t := by omega
  funext x z
  change matrixMul31 L h (matrixMul31 L e f g) u x z =
    matrixMul31 L eh f (matrixMul31 L rfl g u) x z
  rw [matrixMul31_apply,matrixMul31_apply]
  calc
    _ = ∑ a : S, ∑ b : S, L.m h (L.m e (f b z) (g a b)) (u x a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [matrixMul31_apply]
      exact map_sum ((L.m h).flip (u x a)) _ _
    _ = ∑ a : S, ∑ b : S, L.m eh (f b z) (L.m rfl (g a b) (u x a)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact L.assoc e h (f b z) (g a b) (u x a)
    _ = ∑ b : S, ∑ a : S, L.m eh (f b z) (L.m rfl (g a b) (u x a)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [matrixMul31_apply]
      exact (map_sum ((L.m eh) (f b z)) _ _).symm

omit [Fintype S] in
theorem matrixD31_apply (p : ℤ) (f : MatrixDegree31 L p) (x y : S) :
    matrixD31 L p f x y = (L.hom x y).d p (f x y) := rfl

omit [Fintype S] in
theorem matrixTwist31_apply (i p : ℤ) (f : MatrixDegree31 L p) (x y : S) :
    twist i f x y = twist i (f x y) :=
  twist_map (matrixRead31 L x y p) i f

theorem matrixLeibniz31 (e : p+q=n) (f : MatrixDegree31 L p) (g : MatrixDegree31 L q) :
    matrixD31 L n (matrixMul31 L e f g) =
      matrixMul31 L (show p+1+q=n+1 by omega) (matrixD31 L p f) g +
        twist p (matrixMul31 L (show p+(q+1)=n+1 by omega) f (matrixD31 L q g)) := by
  let ep : p+1+q=n+1 := by omega
  let eq : p+(q+1)=n+1 := by omega
  funext x z
  change matrixD31 L n (matrixMul31 L e f g) x z =
    matrixMul31 L ep (matrixD31 L p f) g x z + twist p (matrixMul31 L eq f (matrixD31 L q g)) x z
  rw [matrixD31_apply,matrixTwist31_apply,matrixMul31_apply,map_sum,matrixMul31_apply,matrixMul31_apply]
  simp only [matrixD31_apply]
  calc
    _ = ∑ y : S, (L.m ep ((L.hom y z).d p (f y z)) (g x y) +
        twist p (L.m eq (f y z) ((L.hom x y).d q (g x y)))) := by
      apply Finset.sum_congr rfl
      intro y _
      exact L.leibniz e (f y z) (g x y)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      by_cases hp : p%2=0 <;> simp [twist,hp,Finset.sum_neg_distrib]

#print axioms matrixAssoc31
#print axioms matrixTwist31_apply
#print axioms matrixLeibniz31
end HigherReconstruction.PointRecovery.Morita.Table
end
