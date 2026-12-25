import HigherReconstruction.PaperJoins.Sec085WideTargetHAdjoinStrictEvaluation
import HigherReconstruction.DiagonalSelectedTwExtraction

/- Finite-support graded total algebra of the genuine endomorphisms of a
single object in any native table. The Hom universe may be larger than
the field. In particular we do not replace the true Word endomorphism
complex by a smaller quasi-isomorphic algebra. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85
open PointRecovery.Morita DiagonalTower DiagonalWeights DiagonalEnriched
open HHBarMap.DGSide BarCoderivation
open scoped DirectSum Classical
universe u v w
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O) (X : O)
set_option maxRecDepth 4800

abbrev EndTotal := Table.Suffix.Line.Total T X X

def endPut (n : ℤ) : (T.hom X X).X n →ₗ[k] EndTotal T X :=
  DirectSum.lof k ℤ (T.hom X X).X n

theorem endPutInjective (n : ℤ) : Function.Injective (endPut T X n) :=
  Table.Suffix.Line.tag_inj (L:=T) (X:=X) (Y:=X) (n:=n)

def endRing : Ring (EndTotal T X) where
  __ := inferInstanceAs (AddCommGroup (EndTotal T X))
  one := Table.Suffix.Line.tag (T.id X)
  mul := fun x y => Table.Suffix.Line.mul (L:=T) (X:=X) (Y:=X) (Z:=X) x y
  mul_one := Table.Suffix.Line.id_right
  one_mul := Table.Suffix.Line.id_left
  mul_assoc := Table.Suffix.Line.tag_assoc
  zero_mul x := by
    change Table.Suffix.Line.mul (L:=T) (X:=X) (Y:=X) (Z:=X) 0 x = 0
    rw [map_zero,LinearMap.zero_apply]
  mul_zero x := map_zero _
  left_distrib x y z := map_add _ y z
  right_distrib x y z := by
    change Table.Suffix.Line.mul (L:=T) (X:=X) (Y:=X) (Z:=X) (x+y) z =
      Table.Suffix.Line.mul (L:=T) (X:=X) (Y:=X) (Z:=X) x z +
      Table.Suffix.Line.mul (L:=T) (X:=X) (Y:=X) (Z:=X) y z
    rw [map_add,LinearMap.add_apply]

attribute [local instance] endRing

def endAlgebra : _root_.Algebra k (EndTotal T X) := Algebra.ofModule
  (fun r x y => by
    change Table.Suffix.Line.mul (L:=T) (X:=X) (Y:=X) (Z:=X) (r • x) y =
      r • Table.Suffix.Line.mul (L:=T) x y
    rw [map_smul,LinearMap.smul_apply])
  (fun r x y => map_smul (Table.Suffix.Line.mul (L:=T) (X:=X) (Y:=X) (Z:=X) x) r y)

theorem endPutProd {i j n : ℤ} (e : i+j=n) (x : (T.hom X X).X i)
    (y : (T.hom X X).X j) :
    endPut T X i x * endPut T X j y = endPut T X n (T.m e x y) :=
  (Table.Suffix.Line.tag_mul e x y).symm

def endD : EndTotal T X →ₗ[k] EndTotal T X :=
  DirectSum.toModule k ℤ _ (fun n => (endPut T X (n+1)).comp ((T.hom X X).d n))

theorem endDPut {n : ℤ} (x : (T.hom X X).X n) :
    endD T X (endPut T X n x) = endPut T X (n+1) ((T.hom X X).d n x) := by
  unfold endD endPut
  rw [DirectSum.toModule_lof]
  rfl

theorem endDProd {i : ℤ} (x : (T.hom X X).X i) (y : EndTotal T X) :
    endD T X (endPut T X i x * y) = endD T X (endPut T X i x) * y +
      koszulSign k i • (endPut T X i x * endD T X y) := by
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero,map_zero,mul_zero,mul_zero,smul_zero,add_zero]
  | add y z h g =>
    rw [mul_add,map_add,h,g,mul_add,map_add,mul_add,smul_add,add_add_add_comm]
  | of j y =>
    change endD T X (endPut T X i x * endPut T X j y) =
      endD T X (endPut T X i x) * endPut T X j y +
        koszulSign k i • (endPut T X i x * endD T X (endPut T X j y))
    rw [endPutProd T X (rfl : i+j=i+j),endDPut,T.leibniz,map_add,endDPut,endDPut,
      endPutProd T X (show i+1+j=i+j+1 by omega),
      endPutProd T X (show i+(j+1)=i+j+1 by omega)]
    unfold koszulSign DiagonalWeights.twist
    split
    · rw [one_smul]
    · rw [map_neg,neg_one_smul]

/-- The homogeneous degree n space is the actual nth summand of the
native chain endomorphism complex. -/
def actualWideTableEndTarget85 : Target.{u,v} k where
  T := EndTotal T X
  ring := endRing T X
  alg := endAlgebra T X
  W := fun n => LinearMap.range (endPut T X n)
  d := endD T X
  product := by
    rintro i j _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,(endPutProd T X rfl x y).symm⟩
  leibniz := by
    rintro i _ ⟨x,rfl⟩
    exact endDProd T X x

theorem actualWideTableEndReadIsFaithful85 (n : ℤ) :
    Function.Injective (endPut T X n) := endPutInjective T X n

#print axioms actualWideTableEndTarget85
#print axioms actualWideTableEndReadIsFaithful85
end HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85
end
