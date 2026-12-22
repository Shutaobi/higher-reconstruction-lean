import HigherReconstruction.HHBarSmithSum
import Mathlib.Algebra.MvPolynomial.Eval
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
open scoped Classical
namespace CF
variable {k A Z : Type*} [Field k] [Fintype A]
    {g : A → ℤ} {m : List A → Letters k A}
    {p : List A → A → MvPolynomial Z k}
/-! Polarized Taylor relation, reduced to commuting scalar fields.
Q records the multiplicity of each input monomial. Each coefficient
of p already includes the Taylor factorial. Q = 0 includes the wedge
binary, so the differential terms are present, not dropped. -/
open MvPolynomial

def Polarized (g : A → ℤ) (p : List A → A → MvPolynomial Z k) : Prop :=
  ∀ (w : List A) (c : A) (Q : Z →₀ ℕ),
    ∑ site ∈ (insertionSites w).toFinset, koszulSign k (degree g site.1) *
      ∑ a : A, ∑ d ∈ Finset.antidiagonal Q,
        coeff d.1 (p site.2.1 a) * coeff d.2 (p (site.1 ++ [a] ++ site.2.2) c) = 0

def polynomial (g : A → ℤ) (p : List A → A → MvPolynomial Z k) (w : List A) (c : A) :=
  ∑ site ∈ (insertionSites w).toFinset, C (koszulSign k (degree g site.1)) *
    ∑ a : A, p site.2.1 a * p (site.1 ++ [a] ++ site.2.2) c

theorem identity (e : Polarized g p) (w : List A) (c : A) : polynomial g p w c = 0 := by
  apply MvPolynomial.ext
  intro Q
  simp only [polynomial,coeff_sum,coeff_C_mul,coeff_zero]
  simp only [coeff_mul]
  exact e w c Q

theorem evaluated (e : Polarized g p) (x : Z → k)
    (v : ∀ w a, aeval x (p w a) = m w a) (w : List A) (c : A) :
    ∑ site ∈ (insertionSites w).toFinset, koszulSign k (degree g site.1) *
      ∑ a : A, m site.2.1 a * m (site.1 ++ [a] ++ site.2.2) c = 0 := by
  have h := congrArg (aeval x) (identity e w c)
  simpa only [polynomial,map_sum,map_mul,v,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,
    map_zero] using h

#print axioms identity
#print axioms evaluated
end CF
end HigherReconstruction.Characteristic.Unfold
