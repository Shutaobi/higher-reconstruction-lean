import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21

/-! The one external scalar in the ordinary relative RingQuot is distinct
from all local units. This augmentation uses its actual six relations; it
is not the local-unit augmentation of a dg category and uses no d. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open scoped Classical BigOperators

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeRawScalarAug21 : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₐ[K] K :=
  FreeAlgebra.lift K (fun _ => (0 : K))

theorem relativeRawScalarAug_block21 (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    relativeRawScalarAug21 S K (bareBlock21 K b) = 0 :=
  FreeAlgebra.lift_ι_apply (R:=K) _ b

theorem relativeRawScalarAug_J21 (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    relativeRawScalarAug21 S K (bareCobOneBlock21 K w) = 0 := by
  by_cases h : w = []
  · rw [bareCobOneBlock21, dif_pos h, map_zero]
  · rw [bareCobOneBlock21, dif_neg h, relativeRawScalarAug_block21]

theorem relativeRawScalarAug_respectsRel21
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (r : RelativeNormalBlockRel21 S K x y) :
    relativeRawScalarAug21 S K x = relativeRawScalarAug21 S K y := by
  cases r with
  | vertex i =>
      simp only [map_mul, relativeRawScalarAug_J21, mul_zero]
  | orthogonal i j hij =>
      simp only [map_mul, relativeRawScalarAug_J21, mul_zero, map_zero]
  | left i j b hb =>
      simp only [map_mul, relativeRawScalarAug_J21, relativeRawScalarAug_block21, mul_zero]
  | right i j b hb =>
      simp only [map_mul, relativeRawScalarAug_J21, relativeRawScalarAug_block21, mul_zero]
  | off b hb =>
      rw [relativeRawScalarAug_block21, map_zero]
  | high i b hu hl =>
      rw [relativeRawScalarAug_block21, map_zero]

def relativeNormalScalarAug21 : RelativeNormalBlockAlgebra21 S K →ₐ[K] K :=
  RingQuot.liftAlgHom K
    ⟨relativeRawScalarAug21 S K, fun _ _ r => relativeRawScalarAug_respectsRel21 S K r⟩

theorem relativeNormalScalarAug_mk21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalScalarAug21 S K (relativeNormalBlockMk21 S K x) =
      relativeRawScalarAug21 S K x := by
  change relativeNormalScalarAug21 S K
    (RingQuot.mkAlgHom K (RelativeNormalBlockRel21 S K) x) = _
  rw [relativeNormalScalarAug21, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem relativeNormalScalarAug_J21 (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    relativeNormalScalarAug21 S K (relativeNormalBlockMk21 S K (bareCobOneBlock21 K w)) = 0 :=
  (relativeNormalScalarAug_mk21 S K _).trans (relativeRawScalarAug_J21 S K w)

theorem relativeNormalScalarAug_nonemptyWord21
    {bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))} (h : bs ≠ []) :
    relativeNormalScalarAug21 S K
      (relativeNormalBlockMk21 S K ((bs.map (bareBlock21 K)).prod)) = 0 := by
  cases bs with
  | nil => exact (h rfl).elim
  | cons b bs =>
      rw [List.map_cons, List.prod_cons, relativeNormalScalarAug_mk21, map_mul,
        relativeRawScalarAug_block21, zero_mul]

theorem relativeNormalScalarAug_ground21 (c : K) :
    relativeNormalScalarAug21 S K (algebraMap K (RelativeNormalBlockAlgebra21 S K) c) = c :=
  (relativeNormalScalarAug21 S K).commutes c

theorem relativeNormalScalarAug_no_finite_units21 (F : Finset Slot.{0}) (c : Slot.{0} → K) :
    (∑ i ∈ F, c i • relativeNormalBlockMk21 S K
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])) ≠ (1 : RelativeNormalBlockAlgebra21 S K) := by
  intro h
  have e := congrArg (relativeNormalScalarAug21 S K) h
  rw [map_sum, map_one] at e
  have z :
      (∑ i ∈ F, relativeNormalScalarAug21 S K (c i • relativeNormalBlockMk21 S K
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    calc
      relativeNormalScalarAug21 S K (c i • relativeNormalBlockMk21 S K
          (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])) =
        c i • relativeNormalScalarAug21 S K (relativeNormalBlockMk21 S K
          (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])) :=
            (relativeNormalScalarAug21 S K).toLinearMap.map_smul _ _
      _ = 0 := by rw [relativeNormalScalarAug_J21, smul_zero]
  exact zero_ne_one (z.symm.trans e)

#print axioms relativeRawScalarAug_respectsRel21
#print axioms relativeNormalScalarAug21
#print axioms relativeNormalScalarAug_mk21
#print axioms relativeNormalScalarAug_J21
#print axioms relativeNormalScalarAug_nonemptyWord21
#print axioms relativeNormalScalarAug_ground21
#print axioms relativeNormalScalarAug_no_finite_units21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
