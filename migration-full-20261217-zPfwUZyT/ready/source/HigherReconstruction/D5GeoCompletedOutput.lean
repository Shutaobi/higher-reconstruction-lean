import HigherReconstruction.D5GeoComparison
import HigherReconstruction.D5GeoPullback

/-! 
# Evaluating the completion comparison on R_c
This is the last step following Affine.pullback; the next module supplies
the regular sequence and the map cutting out the singular section
for the given equation. The chart rings themselves need not be finite.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Affine
open Cech BalancedModel Delete
open scoped TensorProduct
open GenericDoubleRoot
universe u

variable {K : Type u} [Field K]
  {R D O : Type u} [CommRing R] [CommRing D] [CommRing O] [Algebra D R] [Algebra K R]
  {Λ E A : Type u} [Ring Λ] [Ring E] [Ring A]
  [Algebra D Λ] [Algebra D E] [Algebra D A]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module D (M n)]
  {j : Λ →ₐ[D] E} {g₀ : E →ₗ[D] M 0} {g : ∀ n, M n →ₗ[D] M (n+1)}
  {p : Λ →ₐ[D] A} {e : Λ}

def Result (K : Type u) [Field K] [Algebra K R] (s : R →+* O)
    (j : Λ →ₐ[D] E) (g₀ : E →ₗ[D] M 0) (g : ∀ n, M n →ₗ[D] M (n+1))
    (p : Λ →ₐ[D] A) (e : Λ) : Prop :=
    (∀ r, Subsingleton (positive (M:=fun n => R ⊗[D] M n)
      (g₀.baseChange R) (fun n => (g n).baseChange R) r)) ∧
    ∀ [Algebra K (R ⊗[D] A)] [IsScalarTower K R (R ⊗[D] A)],
    Ordinary.Output.{u,u,u} K (P:=fun n => R ⊗[D] M n)
      (base R j) (base R p)
      (vertex D R e)
      (g₀.baseChange R) (fun n => (g n).baseChange R)
      s

theorem completed_output (s : R →+* O) (ac : Completed R j g₀ g)
    (del : QuotientBy (base R p) (vertex D R e)) {a b : R}
    (reg : RegularPair a b) (ha : s a = 0) (hb : s b = 0) :
    Result K s j g₀ g p e := by
  have exactR := retyped ac
  refine ⟨no_positive exactR,?_⟩
  intro alg tower
  exact Ordinary.output K (i:=base R j) (q:=base R p) (P:=fun n => R ⊗[D] M n)
    exactR del reg ha hb

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
