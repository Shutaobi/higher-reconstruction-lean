import HigherReconstruction.HR67OriginalNativeVertexCoefficientProduct
import HigherReconstruction.HR67OriginalNativeFirstVertexJet
import HigherReconstruction.GZJetPathAlgebra

/-! Endpoint selection by multiplication in the actual native
length-at-most-one convolution. Products are transported by the
literal path cut, not by an identification of coordinate rings. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

local notation "L" => (pathLength (q:=q))
local notation "Jet₁" => (JetQuotient.Jet L k 1)
local notation "cut₁" => (JetQuotient.cut L 1)
local notation "mul₁" => (JetQuotient.jetProduct L (zeroBilin (k:=k) (q:=q)) 1)
local notation "δ₁" => (originalNativeFirstVertexJet k q)

theorem originalNativeFirstVertexJet_left_coeff (i : I) (x : Jet₁)
    (p : JetQuotient.Short L 1) :
    mul₁ (δ₁ i) x p = if p.val.val.start = i then x p else 0 := by
  obtain ⟨y, rfl⟩ : ∃ y : ZeroArray k q, cut₁ y = x := ⟨_, JetQuotient.cut_extend L 1 x⟩
  let v : ZeroArray k q := originalNativeZeroVertexCoeffs k q i
  have hmul := congrFun (path_cut_mul (k:=k) (q:=q) 1 v y) p
  have hy : extendLinear 0 y p.val.val = y p.val := congrFun (project_extend 0 y) p.val
  have hv : extendLinear 0 v = chart.values (vertex (k:=k) (q:=q) i) :=
    originalNativeZeroVertexCoeffs_extend k q i
  calc
    _ = cut₁ (zeroMul v y) p := hmul
    _ = prod (extendLinear 0 v) (extendLinear 0 y) p.val.val := rfl
    _ = prod (chart.values (vertex (k:=k) (q:=q) i)) (extendLinear 0 y) p.val.val :=
      congrArg (fun z : q.Path → k => prod z (extendLinear 0 y) p.val.val) hv
    _ = _ := (originalNativeVertex_coeffProd_left i (extendLinear 0 y) p.val.val).trans
      (congrArg (fun c : k => if p.val.val.start = i then c else 0) hy)

theorem originalNativeFirstVertexJet_right_coeff (i : I) (x : Jet₁)
    (p : JetQuotient.Short L 1) :
    mul₁ x (δ₁ i) p = if finish q p.val.val.start p.val.val.arrows = i then x p else 0 := by
  obtain ⟨y, rfl⟩ : ∃ y : ZeroArray k q, cut₁ y = x := ⟨_, JetQuotient.cut_extend L 1 x⟩
  let v : ZeroArray k q := originalNativeZeroVertexCoeffs k q i
  have hmul := congrFun (path_cut_mul (k:=k) (q:=q) 1 y v) p
  have hy : extendLinear 0 y p.val.val = y p.val := congrFun (project_extend 0 y) p.val
  have hv : extendLinear 0 v = chart.values (vertex (k:=k) (q:=q) i) :=
    originalNativeZeroVertexCoeffs_extend k q i
  calc
    _ = cut₁ (zeroMul y v) p := hmul
    _ = prod (extendLinear 0 y) (extendLinear 0 v) p.val.val := rfl
    _ = prod (extendLinear 0 y) (chart.values (vertex (k:=k) (q:=q) i)) p.val.val :=
      congrArg (fun z : q.Path → k => prod (extendLinear 0 y) z p.val.val) hv
    _ = _ := (originalNativeVertex_coeffProd_right i (extendLinear 0 y) p.val.val).trans
      (congrArg (fun c : k => if finish q p.val.val.start p.val.val.arrows = i then c else 0) hy)

theorem originalNativeFirstVertexJet_sandwich_coeff (i : I) (x : Jet₁)
    (p : JetQuotient.Short L 1) :
    mul₁ (mul₁ (δ₁ i) x) (δ₁ i) p =
      if p.val.val.start = i ∧ finish q p.val.val.start p.val.val.arrows = i then x p else 0 := by
  rw [originalNativeFirstVertexJet_right_coeff, originalNativeFirstVertexJet_left_coeff]
  by_cases h : finish q p.val.val.start p.val.val.arrows = i
  · simp only [h, if_true, and_true]
  · rw [if_neg h, if_neg (fun hx => h hx.2)]

#print axioms originalNativeFirstVertexJet_left_coeff
#print axioms originalNativeFirstVertexJet_right_coeff
#print axioms originalNativeFirstVertexJet_sandwich_coeff
end HigherReconstruction.PCDual.GZ.Literal
