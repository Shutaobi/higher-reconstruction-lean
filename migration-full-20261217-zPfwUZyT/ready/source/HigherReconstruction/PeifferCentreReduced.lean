import HigherReconstruction.PeifferCentreAction

/-! # Reduction of principal parts, retaining the bimodule structure -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
universe u
variable {k Z A D : Type u} [Field k] [CommRing Z] [Algebra (O k) Z]
  [Ring A] [Algebra k A] [Algebra (O k) A] [IsScalarTower k (O k) A]
  [Algebra Z A] [IsScalarTower (O k) Z A]
  [AddCommGroup D] [Module (O k) D] [Module Z D] [IsScalarTower (O k) Z D]
  [Module.Finite k (A ⧸ atX k A)]

variable (g : Z)
  (h : (Ideal.span {algebraMap (O k) Z X}).radical = (Ideal.span {g}).radical)
  (f : A →ₗ[Z] D) [IsLocalizedModule (Submonoid.powers g) f]
set_option maxHeartbeats 1200000

include h in
theorem centralReduced (sep : Separated k A) :
    let q := Ideal.Quotient.mkₐ (O k) (torsion k A)
    ∃ e : (D ⧸ LinearMap.range (f.restrictScalars (O k))) ≃ₗ[O k] Principal k (Red k A),
      ∀ (a : A) z,
        e (actCentral (k:=k) g f (LinearMap.mulLeft Z a) z) =
          onPrincipal (LinearMap.mulLeft (O k) (q a)) (e z) ∧
        e (actCentral (k:=k) g f (LinearMap.mulRight Z a) z) =
          onPrincipal (LinearMap.mulRight (O k) (q a)) (e z) := by
  let q := Ideal.Quotient.mkₐ (O k) (torsion k A)
  have onto := Ideal.Quotient.mkₐ_surjective (O k) (torsion k A)
  have ker : ∀ a : A, q a = 0 → ∃ j : ℕ, (X : O k)^j • a = 0 := fun a hq => (qzero a).mp hq
  let b := (build sep).basis
  let r := Parameter.Quotient.equiv q onto ker b
  let d := principalComparison g h f
  refine ⟨d.trans r,?_⟩
  intro a z
  simp only [LinearEquiv.trans_apply, d, principalComparison_natural]
  exact ⟨Parameter.Quotient.left q onto ker b a (d z),
    Parameter.Quotient.right q onto ker b a (d z)⟩

#print axioms centralReduced
end HigherReconstruction.ResidueDual.Series

