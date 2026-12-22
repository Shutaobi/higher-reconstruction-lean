import HigherReconstruction.HR67OriginalRawFirstQuotientVertices
import HigherReconstruction.HR67OriginalNativeFirstVertexJetProduct
import HigherReconstruction.HR67GZOriginalNativeShortSpan

/-! The two different exterior idempotents of the same raw first
quotient select original arrow coefficients by source and target.
This acts on the existing End quotient, without comparing bases. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical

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

theorem originalRawChosenFirstLengthQuotientEquiv_corner_forward
    (i j : Option Unit) (x : OriginalEndRadicalSquareJet R M) (b : J) :
    let e := originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F
    let p := originalNativeShortForward q b
    (e (D.radicalSquareSection (Pi.single i 1) * x *
        D.radicalSquareSection (Pi.single j 1)) : Jet₁) p =
      if q.src b = i ∧ q.dst b = j then (e x : Jet₁) p else 0 := by
  let e := originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F
  let p := originalNativeShortForward q b
  let u := D.radicalSquareSection (Pi.single i 1)
  let v := D.radicalSquareSection (Pi.single j 1)
  let μ : Jet₁ → Jet₁ → Jet₁ := JetQuotient.jetProduct (pathLength (q:=Γq)) (zeroBilin (q:=Γq)) 1
  let δ := originalNativeFirstVertexJet k Γq
  have hu : (e u : Jet₁) = δ i :=
    originalRawChosenFirstLengthQuotientEquiv_vertex D E F W normal rev timeRows i
  have hv : (e v : Jet₁) = δ j :=
    originalRawChosenFirstLengthQuotientEquiv_vertex D E F W normal rev timeRows j
  have hmul : (e (u * x * v) : Jet₁) = μ (μ (e u) (e x)) (e v) := by
    change e (u * x * v) = e u * e x * e v
    simp only [map_mul]
  change (e (u * x * v) : Jet₁) p =
    if q.src b = i ∧ q.dst b = j then (e x : Jet₁) p else 0
  calc
    _ = μ (μ (e u) (e x)) (e v) p := congrFun hmul p
    _ = μ (μ (δ i) (e x)) (δ j) p :=
      congrFun (congrArg₂ (fun l r : Jet₁ => μ (μ l (e x)) r) hu hv) p
    _ = _ := by
      have hl := originalNativeFirstVertexJet_left_coeff (q:=Γq) i (e x : Jet₁) p
      have hr := originalNativeFirstVertexJet_right_coeff (q:=Γq) j (μ (δ i) (e x)) p
      by_cases hj : q.dst b = j
      · rw [if_pos (show finish Γq p.val.val.start p.val.val.arrows = j from hj)] at hr
        by_cases hi : q.src b = i
        · rw [if_pos (show p.val.val.start = i from hi)] at hl
          rw [if_pos ⟨hi, hj⟩]
          exact hr.trans hl
        · rw [if_neg (show p.val.val.start ≠ i from hi)] at hl
          rw [if_neg (fun h => hi h.1)]
          exact hr.trans hl
      · rw [if_neg (show finish Γq p.val.val.start p.val.val.arrows ≠ j from hj)] at hr
        rw [if_neg (fun h => hj h.2)]
        exact hr

#print axioms originalRawChosenFirstLengthQuotientEquiv_corner_forward
end HigherReconstruction.FiniteQuotient.Recognition
end
