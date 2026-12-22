import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Raw equations for the native signed retract matrix slots, with
the same shapes, actual integral degrees and degree minus one boundary. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

structure LiteralSignedRetractRows21 (A : Type u) (S T : Shape) where
  leftD : Matrix S.idx S.idx A
  rightD : Matrix T.idx T.idx A
  inc : Matrix T.idx S.idx A
  proj : Matrix S.idx T.idx A
  homotopy : Matrix S.idx S.idx A

namespace LiteralSignedRetractRows21
variable {S T : Shape}

open scoped Classical in
structure Valid (q : LiteralSignedRetractRows21 A S T) (F : A) (n : ℤ) : Prop where
  leftOdd : q.leftD ∈ S.entries S A 1
  leftCurvature : q.leftD * q.leftD = F • (1 : Matrix S.idx S.idx A)
  rightOdd : q.rightD ∈ T.entries T A 1
  rightCurvature : q.rightD * q.rightD = F • (1 : Matrix T.idx T.idx A)
  incGrade : q.inc ∈ S.entries T A n
  projGrade : q.proj ∈ T.entries S A (-n)
  homotopyGrade : q.homotopy ∈ S.entries S A (-1)
  incClosed : q.rightD * q.inc - twist n (q.inc * q.leftD) = 0
  projClosed : q.leftD * q.proj - twist (-n) (q.proj * q.rightD) = 0
  retractBoundary : q.leftD * q.homotopy - twist (-1) (q.homotopy * q.leftD) =
    q.proj * q.inc - 1

def changeCoeffs21 (g : A →+* B) (q : LiteralSignedRetractRows21 A S T) :
    LiteralSignedRetractRows21 B S T :=
  ⟨q.leftD.map g,q.rightD.map g,q.inc.map g,q.proj.map g,q.homotopy.map g⟩

private theorem mapMatrixInj21 {α β : Type*} (g : A →+* B) (h : Function.Injective g) :
    Function.Injective (fun M : Matrix α β A => M.map g) :=
  fun _ _ e => Matrix.ext fun i j => h (congrArg (fun M : Matrix α β B => M i j) e)

private theorem mapEntriesBack21 (g : A →+* B) (h : Function.Injective g)
    (P Q : Shape) (n : ℤ) {x : Matrix Q.idx P.idx A} (e : x.map g ∈ P.entries Q B n) :
    x ∈ P.entries Q A n := by
  intro i j hi
  exact h ((e i j hi).trans (map_zero g).symm)

private theorem mapMatrixMul21 {α β γ : Type*} [Fintype β] (g : A →+* B)
    (x : Matrix α β A) (y : Matrix β γ A) : (x*y).map g = x.map g * y.map g := by
  ext i j
  change g ((x*y) i j) = (x.map g * y.map g) i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

private theorem mapMatrixSMul21 {α β : Type*} (g : A →+* B) (a : A) (x : Matrix α β A) :
    (a • x).map g = g a • x.map g := by
  ext i j
  exact map_mul g a (x i j)

private theorem mapMatrixOne21 {α : Type*} [DecidableEq α] (g : A →+* B) :
    (1 : Matrix α α A).map g = 1 := by
  ext i j
  change g ((1 : Matrix α α A) i j) = (1 : Matrix α α B) i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

private theorem mapMatrixSub21 {α β : Type*} (g : A →+* B) (x y : Matrix α β A) :
    (x-y).map g = x.map g - y.map g := by
  ext i j
  exact map_sub g (x i j) (y i j)

private theorem mapMatrixZero21 {α β : Type*} (g : A →+* B) :
    (0 : Matrix α β A).map g = 0 := by
  ext i j
  exact map_zero g

private theorem mapMatrixTwist21 {α β : Type*} (g : A →+* B) (n : ℤ) (x : Matrix α β A) :
    (twist n x).map g = twist n (x.map g) := by
  unfold twist
  split
  · rfl
  · ext i j
    exact map_neg g (x i j)

theorem valid_of_changeCoeffs21 (g : A →+* B) (hg : Function.Injective g)
    {q : LiteralSignedRetractRows21 A S T} {F : A} {n : ℤ}
    (valid : (q.changeCoeffs21 g).Valid (g F) n) : q.Valid F n := by
  classical
  refine ⟨mapEntriesBack21 g hg S S 1 valid.leftOdd,?_,
    mapEntriesBack21 g hg T T 1 valid.rightOdd,?_,
    mapEntriesBack21 g hg S T n valid.incGrade,mapEntriesBack21 g hg T S (-n) valid.projGrade,
    mapEntriesBack21 g hg S S (-1) valid.homotopyGrade,?_,?_,?_⟩
  · apply mapMatrixInj21 g hg
    change (q.leftD * q.leftD).map g = (F • (1 : Matrix S.idx S.idx A)).map g
    rw [mapMatrixMul21,mapMatrixSMul21,mapMatrixOne21]
    exact valid.leftCurvature
  · apply mapMatrixInj21 g hg
    change (q.rightD * q.rightD).map g = (F • (1 : Matrix T.idx T.idx A)).map g
    rw [mapMatrixMul21,mapMatrixSMul21,mapMatrixOne21]
    exact valid.rightCurvature
  · apply mapMatrixInj21 g hg
    simp only [mapMatrixSub21,mapMatrixMul21,mapMatrixTwist21,mapMatrixZero21]
    exact valid.incClosed
  · apply mapMatrixInj21 g hg
    simp only [mapMatrixSub21,mapMatrixMul21,mapMatrixTwist21,mapMatrixZero21]
    exact valid.projClosed
  · apply mapMatrixInj21 g hg
    simp only [mapMatrixSub21,mapMatrixMul21,mapMatrixTwist21,mapMatrixOne21]
    exact valid.retractBoundary

#print axioms LiteralSignedRetractRows21
#print axioms Valid
#print axioms changeCoeffs21
#print axioms valid_of_changeCoeffs21
end LiteralSignedRetractRows21
end HigherReconstruction.PointRecovery.Morita.Z2
end
