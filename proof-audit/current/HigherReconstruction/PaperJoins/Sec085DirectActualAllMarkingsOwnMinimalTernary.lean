import HigherReconstruction.D5GeoKernelCriterion
import HigherReconstruction.D5GeoKernelEquiv
import HigherReconstruction.PaperJoins.Sec085OriginalOneSideLineOwnNormalizedTernary

/-! Corollary 8.5's literal Aut(A)-orbit assertion from the actual
two nonpositive dg algebras and their own coefficient transfer.
The proof consumes the general fixed-phi criterion and does not
depend on an auxiliary geometric MarkedData wrapper. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HHPrimitive PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open PeifferBar.Adjoined.MinimalIngress
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
variable {k : Type u} [Field k] {Λ Γ A : Type u} [Ring Λ] [Ring Γ] [Ring A]
    [Algebra k Λ] [Algebra k Γ] [Algebra k A]
    (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
    [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
    (F : Pack k W.words.fragment.H0) (G : Pack k Z.words.fragment.H0)
    {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
    {s : (balanced W).Choice} {r : (balanced Z).Choice}
    (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
    (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice)
    (D : Pack k A) (α : W.words.fragment.H0 ≃ₐ[k] A)
    (δ : Z.words.fragment.H0 ≃ₐ[k] A)

omit [Nontrivial W.words.fragment.H0] in
theorem originalOrbitIndependentOfEveryMarking85
    (γ : W.words.fragment.H0 ≃ₐ[k] A) :
    family D (line W F p u₁ D α) = family D (line W F p u₁ D γ) := by
  apply (family_eq D).mpr
  refine ⟨α.symm.trans γ,?_⟩
  apply SetLike.coe_injective
  change (move D (α.symm.trans γ) (line W F p u₁ D α) : Set (HH D.chart.actions 3)) = _
  rw [move_carrier,line_carrier,line_carrier]
  exact F.chart.phiStar_rename D.chart α γ 3 _

variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ] [IsLocalRing T]
  [Algebra k U] [Algebra U Γ] [IsScalarTower k U Γ] [IsLocalRing U]
  [Nontrivial Λ] [Nontrivial Γ] [Module.Finite T Λ] [Module.Finite U Γ]
  [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T]
  (a : Inputs W T) (b : Inputs Z U) (roots : Block.RootCondition k)
  (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
  (res' : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))
  (cos : COS.HasEnvelope a.transfer.M a.transfer.m)

include a b roots res res' cos in
theorem originalAllMarkedFamiliesSeparatedByNoActualFullZigzag85
    (none : IsEmpty (COS.Zigzag (full W) (full Z))) :
    (∀ γ : W.words.fragment.H0 ≃ₐ[k] A,
       family D (line W F p u₁ D α) = family D (line W F p u₁ D γ)) ∧
    (∀ γ : Z.words.fragment.H0 ≃ₐ[k] A,
       family D (line Z G q u₂ D δ) = family D (line Z G q u₂ D γ)) ∧
    Disjoint (family D (line W F p u₁ D α)) (family D (line Z G q u₂ D δ)) ∧
    (∀ β : A ≃ₐ[k] A, move D β (line W F p u₁ D α) ≠ line Z G q u₂ D δ) := by
  have sep (β : A ≃ₐ[k] A) :
      move D β (line W F p u₁ D α) ≠ line Z G q u₂ D δ := by
    intro eq
    obtain ⟨z,_⟩ := (kernel_marked W Z F G p q u₁ u₂ D α δ a b roots res res' cos β).mp eq
    exact none.false z
  refine ⟨fun γ => originalOrbitIndependentOfEveryMarking85 W F p u₁ D α γ,
    fun γ => originalOrbitIndependentOfEveryMarking85 Z G q u₂ D δ γ,?_,sep⟩
  apply (family_disjoint D).mpr
  rintro ⟨β,e⟩
  exact sep β e

omit [Nontrivial Λ] in
theorem originalActualMinimalTernaryMarkedLineCarrier85
    (m : Anchor.Local.Fibre (originalPeifferCoordinates51 W)) :
    (line W F p u₁ D α : Set (HH D.chart.actions 3)) =
      F.chart.phiStar D.chart α 3 ''
        F.chart.canonicalCyclic (originalLHActualTernaryCycle53 W m p.coefficients) := by
  rw [line_carrier]
  exact congrArg (fun X : Set (HH F.chart.actions 3) => F.chart.phiStar D.chart α 3 '' X)
    (ordinaryLineOfOwnF85 W m F.chart p.coefficients u₁)

#print axioms originalOrbitIndependentOfEveryMarking85
#print axioms originalAllMarkedFamiliesSeparatedByNoActualFullZigzag85
#print axioms originalActualMinimalTernaryMarkedLineCarrier85
end HigherReconstruction.D5Contact.Formal.Geometry.First
end
