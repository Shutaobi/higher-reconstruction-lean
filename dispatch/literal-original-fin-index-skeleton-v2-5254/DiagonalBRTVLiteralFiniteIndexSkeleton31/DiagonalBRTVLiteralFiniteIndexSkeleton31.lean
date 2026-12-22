import HigherReconstruction.DiagonalBRTVLiteralFinMatrixReindex31
import HigherReconstruction.DiagonalBRTVLiteral

/-! An actually small code for finite literal matrix factorizations.
Reindex each original finite Shape by its exact Fintype.equivFin and
preserve its actual graded differential and potential equation.
The next strict even permutation arrows, not this object normalization
alone, will give coverage in the original dg table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u
variable {A : Type u} [CommRing A] {f : A}

def literalFiniteIndexShape31 (n : ℕ) (w : Fin n → ℤ) : Z2.Shape :=
  ⟨Fin n,w⟩

/-- This code lives in the coefficient universe, unlike the arbitrary
finite-Type Shape argument of the original label. -/
structure LiteralFiniteIndexFactor31 (A : Type u) [CommRing A] (f : A) : Type u where
  rank : ℕ
  w : Fin rank → ℤ
  D : Matrix (Fin rank) (Fin rank) A
  odd : D ∈ (literalFiniteIndexShape31 rank w).entries (literalFiniteIndexShape31 rank w) A 1
  square : D * D = f • (1 : Matrix (Fin rank) (Fin rank) A)

def literalFiniteIndexFactor_toOriginal31 (X : LiteralFiniteIndexFactor31 A f) :
    Z2.Factor A f :=
  ⟨literalFiniteIndexShape31 X.rank X.w,X.D,X.odd,by
    refine X.square.trans ?_
    congr 1
    have aux (d e : DecidableEq (Fin X.rank)) :
        (letI := d; (1 : Matrix (Fin X.rank) (Fin X.rank) A)) =
        (letI := e; (1 : Matrix (Fin X.rank) (Fin X.rank) A)) := by rw [Subsingleton.elim d e]
    exact aux _ _⟩

def literalFiniteIndexSkeletonLabel31 (X : LiteralFiniteIndexFactor31 A f) : Z2.Label f :=
  ULift.up (literalFiniteIndexFactor_toOriginal31 X)

def literalFiniteIndexNormalizeFactor31 (Q : Z2.Factor A f) : LiteralFiniteIndexFactor31 A f := by
  classical
  let e := Fintype.equivFin Q.size.idx
  let w (i : Fin (Fintype.card Q.size.idx)) := Q.size.w (e.symm i)
  refine ⟨Fintype.card Q.size.idx,w,literalFinMatrixReindex31 e Q.D,?_,?_⟩
  · intro i j h
    exact Q.odd (e.symm i) (e.symm j) h
  · calc
      _ = literalFinMatrixReindex31 e (Q.D * Q.D) :=
        (literalFinMatrixReindex_mul31 e Q.D Q.D).symm
      _ = literalFinMatrixReindex31 e (f • (1 : Matrix Q.size.idx Q.size.idx A)) :=
        congrArg (literalFinMatrixReindex31 e) Q.square
      _ = _ := by rw [literalFinMatrixReindex_smul31,literalFinMatrixReindex_one31]

def literalFiniteIndexNormalizedOriginal31 (Q : Z2.Factor A f) : Z2.Factor A f :=
  literalFiniteIndexFactor_toOriginal31 (literalFiniteIndexNormalizeFactor31 Q)

theorem literalFiniteIndexNormalized_entry31 (Q : Z2.Factor A f)
    (i j : Fin (Fintype.card Q.size.idx)) :
    (literalFiniteIndexNormalizedOriginal31 Q).D i j =
      Q.D ((Fintype.equivFin Q.size.idx).symm i) ((Fintype.equivFin Q.size.idx).symm j) :=
  rfl

#print axioms literalFiniteIndexFactor_toOriginal31
#print axioms literalFiniteIndexNormalizeFactor31
#print axioms literalFiniteIndexNormalized_entry31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
