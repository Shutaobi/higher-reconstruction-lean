import HigherReconstruction.DiagonalBRTVLiteralCoefficientMatrix21

/-! The literal coefficientwise map in every degree of the actual
finite-matrix Hom. The target is the same parity shape, with the
entrywise coefficient-changed odd differential. No degreewise
surjectivity of the scalar map is asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cls onCycles onH onH_cls)
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
  [CommRing A] [CommRing B]
variable (g : A →+* B) (φ : k →+* A) {f : A} {q r t : Label f}
local notation "S₀" => (literal φ f).dg
local notation "T₀" => (literal (g.comp φ) (g f)).dg

def literalCoefficientEntry21 (n : ℤ) (x : ((S₀).hom q r).X n) :
    ((T₀).hom (coefficientLabel21 g q) (coefficientLabel21 g r)).X n :=
  ⟨coefficientMatrix21 g (raw φ x),
    coefficientMatrix_grade21 g q.down.size r.down.size n x.property⟩

theorem literalCoefficientEntry_raw21 (n : ℤ) (x : ((S₀).hom q r).X n) :
    raw (g.comp φ) (literalCoefficientEntry21 g φ n x) =
      coefficientMatrix21 g (raw φ x) := rfl

theorem literalCoefficientEntry_d21 (n : ℤ) (x : ((S₀).hom q r).X n) :
    ((T₀).hom (coefficientLabel21 g q) (coefficientLabel21 g r)).d n
      (literalCoefficientEntry21 g φ n x) =
    literalCoefficientEntry21 g φ (n+1) (((S₀).hom q r).d n x) := by
  apply Subtype.ext
  change raw (g.comp φ)
        (((T₀).hom (coefficientLabel21 g q) (coefficientLabel21 g r)).d n
          (literalCoefficientEntry21 g φ n x)) =
    coefficientMatrix21 g (raw φ (((S₀).hom q r).d n x))
  simp only [entry_d, literalCoefficientEntry_raw21, coefficientLabel_D21,
    map_sub, coefficientMatrix_mul21, coefficientMatrix_twist21]

theorem literalCoefficientEntry_mul21 {n m l : ℤ} (e : n+m=l)
    (x : ((S₀).hom r t).X n) (y : ((S₀).hom q r).X m) :
    (T₀).m e (literalCoefficientEntry21 g φ n x) (literalCoefficientEntry21 g φ m y) =
      literalCoefficientEntry21 g φ l ((S₀).m e x y) := by
  apply Subtype.ext
  change raw (g.comp φ)
      ((T₀).m e (literalCoefficientEntry21 g φ n x) (literalCoefficientEntry21 g φ m y)) =
    coefficientMatrix21 g (raw φ ((S₀).m e x y))
  simp only [entry_mul, literalCoefficientEntry_raw21, coefficientMatrix_mul21]

theorem literalCoefficientEntry_id21 (q : Label f) :
    literalCoefficientEntry21 g φ 0 ((S₀).id q) = (T₀).id (coefficientLabel21 g q) := by
  classical
  apply Subtype.ext
  change coefficientMatrix21 g (raw φ ((S₀).id q)) =
    raw (g.comp φ) ((T₀).id (coefficientLabel21 g q))
  rw [entry_id, entry_id, coefficientMatrix_one21]

def literalCoefficientChain21 (q r : Label f) :
    Chain ((S₀).hom q r) ((T₀).hom (coefficientLabel21 g q) (coefficientLabel21 g r)) where
  app n :=
    { toFun := literalCoefficientEntry21 g φ n
      map_add' := fun x y => Subtype.ext (by ext i j; exact map_add g _ _)
      map_smul' := fun a x => Subtype.ext (by ext i j; exact map_mul g (φ a) _) }
  comm n x := literalCoefficientEntry_d21 g φ n x

theorem literalCoefficientCycle_orderedRaw21 (n : ℤ) (x : (S₀).ZMap q q n)
    (w : List (Matrix q.down.size.idx q.down.size.idx A))
    (h : raw φ x.val = w.prod) :
    raw (g.comp φ) (onCycles (literalCoefficientChain21 g φ q q) n x).val =
      (w.map (coefficientMatrix21 g)).prod := by
  change coefficientMatrix21 g (raw φ x.val) = _
  rw [h, coefficientMatrix_prod21]

theorem literalCoefficientClass_read21 (n : ℤ) (x : (S₀).ZMap q q n) :
    onH (literalCoefficientChain21 g φ q q) n (cls ((S₀).hom q q) n x) =
      cls ((T₀).hom (coefficientLabel21 g q) (coefficientLabel21 g q)) n
        (onCycles (literalCoefficientChain21 g φ q q) n x) := by
  apply onH_cls

#print axioms literalCoefficientEntry_d21
#print axioms literalCoefficientEntry_mul21
#print axioms literalCoefficientEntry_id21
#print axioms literalCoefficientChain21
#print axioms literalCoefficientCycle_orderedRaw21
#print axioms literalCoefficientClass_read21
end HigherReconstruction.PointRecovery.Morita.Z2
end
