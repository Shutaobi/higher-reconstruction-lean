import HigherReconstruction.HR67GZOriginalLengthOneVertex
import HigherReconstruction.HR67OriginalRawSquareRead

/-! The actual first-layer arrow read along the exact original F. For
a: i → j the two balanced semisimple actions on its image are evaluation
at i on the left and at j on the right. No inverse chart is chosen. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} {E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)}
  (F : (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
    (Raw.forget (E.differential.pc none)).data)

local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "B" => (Option Unit → k)

/-- The augmentation comparison of the chosen F on this literal
arrow is exactly the one premise needed to land in the first layer. -/
def originalRawLengthOneRead (j : J)
    (haug : D.pcRead (F.f.f (nativeOriginalLengthOne (k:=k) q j)) = 0) :
    ↥D.originalArrowLayer :=
  ⟨originalRawSquareRead F (nativeOriginalLengthOne q j), by
    change D.radicalSquareRead (originalRawSquareRead F (nativeOriginalLengthOne q j)) = 0
    exact (originalRawSquareRead_radicalRead F D _).trans haug⟩

theorem originalRawLengthOneRead_marks
    (hmarks : ∀ i, F.f.f (vertex (k:=k) (q:=PCDual.GZ.gamma q) i) = D.pcSection (Pi.single i 1))
    (j : J)
    (haug : D.pcRead (F.f.f (nativeOriginalLengthOne (k:=k) q j)) = 0) :
    let x : Q := (originalRawLengthOneRead D F j haug).val
    D.radicalSquareSection (Pi.single (q.src j) 1) * x = x ∧
      x * D.radicalSquareSection (Pi.single (q.dst j) 1) = x := by
  let y := nativeOriginalLengthOne (k:=k) q j
  let x : Q := originalRawSquareRead F y
  change D.radicalSquareSection (Pi.single (q.src j) 1) * x = x ∧
    x * D.radicalSquareSection (Pi.single (q.dst j) 1) = x
  constructor
  · rw [← originalRawSquareRead_vertex F D hmarks (q.src j)]
    change originalRawSquareRead F (vertex (q:=PCDual.GZ.gamma q) (q.src j)) *
      originalRawSquareRead F y = originalRawSquareRead F y
    rw [← originalRawSquareRead_mul F]
    exact congrArg (originalRawSquareRead F) (nativeOriginalLengthOne_left q j)
  · rw [← originalRawSquareRead_vertex F D hmarks (q.dst j)]
    change originalRawSquareRead F y *
      originalRawSquareRead F (vertex (q:=PCDual.GZ.gamma q) (q.dst j)) = originalRawSquareRead F y
    rw [← originalRawSquareRead_mul F]
    exact congrArg (originalRawSquareRead F) (nativeOriginalLengthOne_right q j)

private theorem originalMarkScalar_left (l : B) (i : Option Unit) :
    l * (Pi.single i 1 : B) = (l i) • (Pi.single i 1 : B) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [Pi.single_apply]
  · simp [Pi.single_apply, hj]

private theorem originalMarkScalar_right (r : B) (i : Option Unit) :
    (Pi.single i 1 : B) * r = (r i) • (Pi.single i 1 : B) := by
  rw [mul_comm]
  exact originalMarkScalar_left r i

theorem originalRawLengthOneRead_balanced
    (hmarks : ∀ i, F.f.f (vertex (k:=k) (q:=PCDual.GZ.gamma q) i) = D.pcSection (Pi.single i 1))
    (j : J)
    (haug : D.pcRead (F.f.f (nativeOriginalLengthOne (k:=k) q j)) = 0) (l r : B) :
    let x : Q := (originalRawLengthOneRead D F j haug).val
    D.radicalSquareSection l * x * D.radicalSquareSection r =
      (l (q.src j) * r (q.dst j)) • x := by
  let x : Q := (originalRawLengthOneRead D F j haug).val
  let eL : Q := D.radicalSquareSection (Pi.single (q.src j) 1)
  let eR : Q := D.radicalSquareSection (Pi.single (q.dst j) 1)
  have hm : eL * x = x ∧ x * eR = x := originalRawLengthOneRead_marks D F hmarks j haug
  have hL : D.radicalSquareSection l * eL = (l (q.src j)) • eL := by
    change D.radicalSquareSection l * D.radicalSquareSection (Pi.single (q.src j) 1) =
      (l (q.src j)) • D.radicalSquareSection (Pi.single (q.src j) 1)
    rw [← map_mul, originalMarkScalar_left, map_smul]
  have hR : eR * D.radicalSquareSection r = (r (q.dst j)) • eR := by
    change D.radicalSquareSection (Pi.single (q.dst j) 1) * D.radicalSquareSection r =
      (r (q.dst j)) • D.radicalSquareSection (Pi.single (q.dst j) 1)
    rw [← map_mul, originalMarkScalar_right, map_smul]
  have hl : D.radicalSquareSection l * x = (l (q.src j)) • x := by
    calc
      _ = D.radicalSquareSection l * (eL * x) := congrArg (fun z => D.radicalSquareSection l * z) hm.1.symm
      _ = (D.radicalSquareSection l * eL) * x := (mul_assoc _ _ _).symm
      _ = _ := by rw [hL,Algebra.smul_mul_assoc,hm.1]
  have hr : x * D.radicalSquareSection r = (r (q.dst j)) • x := by
    calc
      _ = (x * eR) * D.radicalSquareSection r := congrArg (fun z => z * D.radicalSquareSection r) hm.2.symm
      _ = x * (eR * D.radicalSquareSection r) := mul_assoc _ _ _
      _ = _ := by rw [hR,Algebra.mul_smul_comm,hm.2]
  change D.radicalSquareSection l * x * D.radicalSquareSection r =
    (l (q.src j) * r (q.dst j)) • x
  rw [hl,Algebra.smul_mul_assoc,hr,smul_smul]

#print axioms originalRawLengthOneRead_marks
#print axioms originalRawLengthOneRead_balanced
end HigherReconstruction.FiniteQuotient.Recognition
end
