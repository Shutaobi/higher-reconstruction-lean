import HigherReconstruction.GZJetPathAlgebra
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRadicalSquare

/-! The same original End map through length one is multiplicative
for the genuine truncated native convolution ring. There is no
pointwise product on this jet, and no new H⁰ comparison is chosen. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical
universe u

def originalNativeFirstJetBilin (k : Type u) {I J : Type u} [Field k]
    (q : GradedQuiver I J) : PCDual.GZ.Jacobi.Bilin k (JetQuotient.Jet (pathLength (q:=q)) k 1) :=
  JetQuotient.jetBilin (pathLength (q:=q)) (zeroBilin (k:=k) (q:=q)) 1 (path_cut_mul 1)

abbrev OriginalNativeFirstJetRing (k : Type u) {I J : Type u} [Field k] (q : GradedQuiver I J) :=
  (originalNativeFirstJetBilin k q).carrier.T

variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)] [Fintype J]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
  (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Λ" => Module.End R (R × M)
local notation "X" => (C R M).data k
local notation "B₁" => (originalNativeFirstJetBilin k (PCDual.GZ.gamma q))
variable (F : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget (E.differential.pc none)).data)
local notation "ψ" => (originalRawChosenZeroArrayValue E F)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)

theorem originalRawChosenFirstLengthCut_product (u v : Λ) :
    cut₁ (u*v) = (B₁).mul (cut₁ u) (cut₁ v) := by
  obtain ⟨x,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F u
  obtain ⟨y,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F v
  rw [← originalRawChosenZeroArrayValue_mul E F,
    originalRawChosenFirstLengthCut_value E W normal rev timeRows F (zeroMul x y),
    originalRawChosenFirstLengthCut_value E W normal rev timeRows F x,
    originalRawChosenFirstLengthCut_value E W normal rev timeRows F y]
  exact (path_cut_mul (k:=k) (q:=Γq) 1 x y).symm

theorem originalRawChosenFirstLengthCut_surjective : Function.Surjective cut₁ := by
  intro y
  let x := JetQuotient.extend (pathLength (q:=Γq)) 1 y
  exact ⟨ψ x,(originalRawChosenFirstLengthCut_value E W normal rev timeRows F x).trans
    (JetQuotient.cut_extend (pathLength (q:=Γq)) 1 y)⟩

theorem originalRawChosenFirstLengthCut_one : cut₁ (1 : Λ) = (B₁).one := by
  obtain ⟨x,hx⟩ := originalRawChosenFirstLengthCut_surjective E W normal rev timeRows F (B₁).one
  calc
    _ = (B₁).mul (cut₁ 1) (B₁).one := ((B₁).right _).symm
    _ = (B₁).mul (cut₁ 1) (cut₁ x) := congrArg ((B₁).mul (cut₁ 1)) hx.symm
    _ = cut₁ (1*x) := (originalRawChosenFirstLengthCut_product E W normal rev timeRows F 1 x).symm
    _ = _ := (congrArg cut₁ (one_mul x)).trans hx

def originalRawChosenFirstLengthRingRead : Λ →ₐ[k] OriginalNativeFirstJetRing k Γq where
  toFun := cut₁
  map_zero' := map_zero cut₁
  map_add' := map_add cut₁
  map_one' := originalRawChosenFirstLengthCut_one E W normal rev timeRows F
  map_mul' := originalRawChosenFirstLengthCut_product E W normal rev timeRows F
  commutes' := by
    intro c
    change cut₁ (algebraMap k Λ c) = c • (B₁).one
    have h : algebraMap k Λ c = c • (1 : Λ) := by rw [Algebra.smul_def,mul_one]
    rw [h,map_smul,originalRawChosenFirstLengthCut_one]

#print axioms originalRawChosenFirstLengthCut_product
#print axioms originalRawChosenFirstLengthCut_surjective
#print axioms originalRawChosenFirstLengthRingRead
end HigherReconstruction.FiniteQuotient.Recognition
end
