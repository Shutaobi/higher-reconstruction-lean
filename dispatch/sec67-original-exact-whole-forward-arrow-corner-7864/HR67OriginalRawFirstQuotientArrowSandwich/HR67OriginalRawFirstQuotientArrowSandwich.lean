import HigherReconstruction.HR67OriginalRawFirstQuotientArrow
import HigherReconstruction.HR67OriginalRawFirstQuotientVertices
import HigherReconstruction.HR67OriginalNativeFirstVertexJetProduct

/-! The same Raw F's original forward class lies in its indicated
primitive corner of Λ/J², as an equality of quotient elements.
Both exterior marks are from the actual original split augmentation. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical

private theorem originalNativeFirstJet_sandwich_forwardAtom
    {k I J : Type} [Field k] (q : GradedQuiver I J) (b : J) (i j : I) :
    let L := pathLength (q:=PCDual.GZ.gamma q)
    let μ := JetQuotient.jetProduct L (zeroBilin (k:=k) (q:=PCDual.GZ.gamma q)) 1
    let δ := originalNativeFirstVertexJet k (PCDual.GZ.gamma q)
    let x : JetQuotient.Jet L k 1 := Pi.single (originalNativeShortForward q b) 1
    μ (μ (δ i) x) (δ j) =
      if q.src b = i ∧ q.dst b = j then x else 0 := by
  let L := pathLength (q:=PCDual.GZ.gamma q)
  let μ := JetQuotient.jetProduct L (zeroBilin (k:=k) (q:=PCDual.GZ.gamma q)) 1
  let δ := originalNativeFirstVertexJet k (PCDual.GZ.gamma q)
  let w := originalNativeShortForward q b
  let x : JetQuotient.Jet L k 1 := Pi.single w 1
  change μ (μ (δ i) x) (δ j) = if q.src b = i ∧ q.dst b = j then x else 0
  funext p
  by_cases hp : p = w
  · subst p
    have hl := originalNativeFirstVertexJet_left_coeff (q:=PCDual.GZ.gamma q) i x w
    have hr := originalNativeFirstVertexJet_right_coeff (q:=PCDual.GZ.gamma q) j (μ (δ i) x) w
    by_cases hj : q.dst b = j
    · rw [if_pos (show finish (PCDual.GZ.gamma q) w.val.val.start w.val.val.arrows = j from hj)] at hr
      by_cases hi : q.src b = i
      · rw [if_pos (show w.val.val.start = i from hi)] at hl
        rw [if_pos ⟨hi, hj⟩]
        exact hr.trans hl
      · rw [if_neg (show w.val.val.start ≠ i from hi)] at hl
        rw [if_neg (fun h => hi h.1)]
        exact hr.trans hl
    · rw [if_neg (show finish (PCDual.GZ.gamma q) w.val.val.start w.val.val.arrows ≠ j from hj)] at hr
      rw [if_neg (fun h => hj h.2)]
      exact hr
  · have hx : x p = 0 := Pi.single_eq_of_ne hp
    have hl := originalNativeFirstVertexJet_left_coeff (q:=PCDual.GZ.gamma q) i x p
    have hr := originalNativeFirstVertexJet_right_coeff (q:=PCDual.GZ.gamma q) j (μ (δ i) x) p
    have hz : μ (δ i) x p = 0 := by
      by_cases hi : p.val.val.start = i
      · rw [if_pos hi] at hl
        exact hl.trans hx
      · rw [if_neg hi] at hl
        exact hl
    have hm : μ (μ (δ i) x) (δ j) p = 0 := by
      by_cases hj : finish (PCDual.GZ.gamma q) p.val.val.start p.val.val.arrows = j
      · rw [if_pos hj] at hr
        exact hr.trans hz
      · rw [if_neg hj] at hr
        exact hr
    by_cases h : q.src b = i ∧ q.dst b = j
    · rw [if_pos h]
      exact hm.trans hx.symm
    · rw [if_neg h]
      exact hm

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)] [Fintype J]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)
    (W : Series k J) (normal : Normal q W)
    (rev : ∀ j p, E.d (Literal.single (q:=q) (q.dst j) [PCDual.GZ.reverse j]) p = gradient q W j p)
    (timeRows : ∀ i p, E.d (Literal.single (q:=q) i [PCDual.GZ.time i]) p = bracket q k Finset.univ i p)

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Jet₁" => (JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma q)) k 1)

theorem originalRawChosenForwardArrowLayer_sandwich (b : J) (i j : Option Unit) :
    let x := (originalRawChosenForwardArrowLayer E F D b).val
    D.radicalSquareSection (Pi.single i 1) * x * D.radicalSquareSection (Pi.single j 1) =
      if q.src b = i ∧ q.dst b = j then x else 0 := by
  let e := originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F
  let x := (originalRawChosenForwardArrowLayer E F D b).val
  let u := D.radicalSquareSection (Pi.single i 1)
  let v := D.radicalSquareSection (Pi.single j 1)
  let μ : Jet₁ → Jet₁ → Jet₁ := JetQuotient.jetProduct (pathLength (q:=Γq)) (zeroBilin (q:=Γq)) 1
  let δ := originalNativeFirstVertexJet k Γq
  let w : Jet₁ := Pi.single (originalNativeShortForward q b) (1 : k)
  have hu : (e u : Jet₁) = δ i :=
    originalRawChosenFirstLengthQuotientEquiv_vertex D E F W normal rev timeRows i
  have hv : (e v : Jet₁) = δ j :=
    originalRawChosenFirstLengthQuotientEquiv_vertex D E F W normal rev timeRows j
  have hx : (e x : Jet₁) = w :=
    originalRawChosenForwardArrowLayer_firstJet E F D W normal rev timeRows b
  have hmul : (e (u * x * v) : Jet₁) = μ (μ (e u) (e x)) (e v) := by
    change e (u * x * v) = e u * e x * e v
    simp only [map_mul]
  change u * x * v = if q.src b = i ∧ q.dst b = j then x else 0
  apply e.injective
  calc
    _ = μ (μ (e u) (e x)) (e v) := hmul
    _ = μ (μ (δ i) w) (δ j) := by rw [hu, hx, hv]
    _ = _ := by
      have hc := originalNativeFirstJet_sandwich_forwardAtom (k:=k) q b i j
      change (μ (μ (δ i) w) (δ j) : Jet₁) =
        e (if q.src b = i ∧ q.dst b = j then x else 0)
      by_cases h : q.src b = i ∧ q.dst b = j
      · rw [if_pos h] at hc
        rw [if_pos h]
        exact hc.trans hx.symm
      · rw [if_neg h] at hc
        rw [if_neg h, map_zero]
        exact hc

#print axioms originalRawChosenForwardArrowLayer_sandwich
end HigherReconstruction.FiniteQuotient.Recognition
end
