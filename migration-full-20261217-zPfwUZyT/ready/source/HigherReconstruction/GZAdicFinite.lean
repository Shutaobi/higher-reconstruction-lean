import HigherReconstruction.GZAdicQuotient
import HigherReconstruction.CompletedBarFiniteRingJets
import HigherReconstruction.CompletedBarFiniteModuleJets
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
open CompletedBarAdicTower CompletedBarFiniteRingJets CompletedBarFiniteModuleJets
universe u
variable (k R A : Type u) [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    (I : Ideal R)
variable [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ I)]

theorem finite_jets (n : ℕ) : FiniteDimensional k (ModuleQuot R A I n) := by
  letI : FiniteDimensional k (RingQuot R I n) := finite_ring_jets I n
  exact finite_dimensional_module_quotient k R A I n

/-- The noncommutative Artinian-ring radical nilpotence theorem, specialized
to finite-dimensional algebras; mathlib Artinian/Ring, not Stacks' commutative version. -/
def ArtinNilpotence : Prop :=
  ∀ (B : Type u) [Ring B] [Algebra k B] [FiniteDimensional k B],
    ∃ N : ℕ, (radical B)^N = ⊥

omit [Algebra k R] [IsScalarTower k R A] [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ I)] in
theorem complete_finite_cofinal [IsAdicComplete I A] (nil : ArtinNilpotence k)
    (B : Type u) [Ring B] [Algebra k B] [FiniteDimensional k B]
    (q : A →ₐ[k] B) (surj : Function.Surjective q)
    (ker : RingHom.ker q.toRingHom = jetIdeal I 1) :
    ∃ N : ℕ, ∀ r : ℕ, (radical A)^(N*r) ≤ jetIdeal I r ∧ jetIdeal I r ≤ (radical A)^r := by
  obtain ⟨N,h⟩ := nil B
  exact ⟨N,cofinal I N (nilpotent_lift I q.toRingHom surj ker h)⟩

abbrev actualJet (n : ℕ) := A ⧸ jetIdeal I (A:=A) n

def actualReduction (n : ℕ) : A →ₐ[k] actualJet R A I n :=
  Ideal.Quotient.mkₐ k (jetIdeal I n)

omit [Algebra k R] [IsScalarTower k R A] [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ I)] in
theorem actualReduction_surj (n : ℕ) :
    Function.Surjective (actualReduction k R A I n) := Ideal.Quotient.mk_surjective

omit [Algebra k R] [IsScalarTower k R A] [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ I)] in
theorem actualReduction_ker (n : ℕ) :
    RingHom.ker (actualReduction k R A I n).toRingHom = jetIdeal I n := by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

theorem actual_finite (n : ℕ) : FiniteDimensional k (actualJet R A I n) := by
  letI := finite_jets k R A I n
  let S := (ModulePower R A I n).restrictScalars k
  let e := Submodule.Quotient.restrictScalarsEquiv (S:=k) (ModulePower R A I n)
  letI : Module.Finite k (A ⧸ S) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let q := actualReduction k R A I n
  have H : S ≤ LinearMap.ker q.toLinearMap := by
    intro a ha
    change q a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let f := S.liftQ q.toLinearMap H
  exact Module.Finite.of_surjective f (by
    intro y
    obtain ⟨x,rfl⟩ := actualReduction_surj k R A I n y
    exact ⟨S.mkQ x,rfl⟩)

theorem actual_cofinal [IsAdicComplete I A] (nil : ArtinNilpotence k) :
    ∃ N : ℕ, ∀ r : ℕ, (radical A)^(N*r) ≤ jetIdeal I r ∧ jetIdeal I r ≤ (radical A)^r := by
  letI := actual_finite k R A I 1
  exact complete_finite_cofinal k R A I nil _ (actualReduction k R A I 1)
    (actualReduction_surj k R A I 1) (actualReduction_ker k R A I 1)

#print axioms actual_finite
#print axioms actual_cofinal
#print axioms finite_jets
#print axioms complete_finite_cofinal
end HigherReconstruction.PCDual.GZ.AdicRadical

