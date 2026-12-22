import HigherReconstruction.PeifferOrbitReindex
import HigherReconstruction.PeifferGeometricCriterion
/-! Mark the actual normalized Hochschild submodule in one fixed
coefficient chart on the common ordinary algebra. The chart need not
be part of the input: reindex the first parameter to obtain one. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
variable {k : Type u} [Field k] {Λ Γ A : Type u} [Ring Λ] [Ring Γ] [Ring A]
  [Algebra k Λ] [Algebra k Γ] [Algebra k A]
  (W : HAdjoin.Data k Λ)
  (Z : HAdjoin.Data k Γ)
  (F : Pack k W.words.fragment.H0) (G : Pack k Z.words.fragment.H0)
  {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))
  (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice)
  (D : Pack k A) (α : W.words.fragment.H0 ≃ₐ[k] A)
  (δ : Z.words.fragment.H0 ≃ₐ[k] A)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 7500

def common : Pack k A where
  R := F.R
  chart := F.chart.reindex α

def marked : Set (HH D.chart.actions 3) :=
  F.chart.phiStar D.chart α 3 '' F.chart.canonicalCyclic (p.coefficients.cycle u₁)

theorem renamed (γ : W.words.fragment.H0 ≃ₐ[k] A) :
    D.chart.phiStar D.chart (α.symm.trans γ) 3 '' marked W F p u₁ D α =
      marked W F p u₁ D γ :=
  F.chart.phiStar_rename D.chart α γ 3 _

def Orbit : Prop :=
  ∃ β : A ≃ₐ[k] A,
    D.chart.phiStar D.chart β 3 '' marked W F p u₁ D α = marked Z G q u₂ D δ

theorem transport (β : A ≃ₐ[k] A) :
    D.chart.phiStar D.chart β 3 '' marked W F p u₁ D α = marked Z G q u₂ D δ ↔
    EqualCyclic W Z ((α.trans β).trans δ.symm) F G p q u₁ u₂ :=
  F.chart.marked_orbit G.chart D.chart α δ β (p.coefficients.cycle u₁) (q.coefficients.cycle u₂)

/-- For orbit equality the coefficient chart and the two markings
can vary: the same criterion on the original two algebras results. -/
theorem orbit_iff :
    Orbit W Z F G p q u₁ u₂ D α δ ↔
      ∃ φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0,
        EqualCyclic W Z φ F G p q u₁ u₂ := by
  constructor
  · rintro ⟨β,h⟩
    exact ⟨_,(transport W Z F G p q u₁ u₂ D α δ β).mp h⟩
  · rintro ⟨φ,h⟩
    let β := (α.symm.trans φ).trans δ
    refine ⟨β,(transport W Z F G p q u₁ u₂ D α δ β).mpr ?_⟩
    have eq : (α.trans β).trans δ.symm = φ := by ext; simp [β]
    rwa [eq]
end First
end HigherReconstruction.D5Contact.Formal.Geometry
