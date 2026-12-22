import Mathlib.Algebra.Module.Torsion
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Adic ring jets are finite-dimensional over the ground field when the
residue algebra is finite-dimensional and R is Noetherian. The induction
uses the actual quotient maps, not a supplied exact sequence. -/

namespace HigherReconstruction.CompletedBarFiniteRingJets

open scoped Pointwise
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable (I : Ideal R)

abbrev Layer (n : ℕ) := (I ^ n : Ideal R) ⧸
  (I • (⊤ : Submodule R (I ^ n : Ideal R)))

def layerReduction (n : ℕ) :
    (I ^ n : Ideal R) →ₛₗ[Ideal.Quotient.mk I] Layer I n where
  toFun := (I • (⊤ : Submodule R (I ^ n : Ideal R))).mkQ
  map_add' := (I • (⊤ : Submodule R (I ^ n : Ideal R))).mkQ.map_add
  map_smul' r x := (Module.Quotient.mk_smul_mk (M := (I ^ n : Ideal R)) (I := I) r x).symm

instance layerTower (n : ℕ) : IsScalarTower k (R ⧸ I) (Layer I n) where
  smul_assoc c r x := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x,rfl⟩ := (I • (⊤ : Submodule R (I ^ n : Ideal R))).mkQ_surjective x
    have hc : c • Ideal.Quotient.mk I r = Ideal.Quotient.mk I (c • r) :=
      ((Ideal.Quotient.mkₐ k I).toLinearMap.map_smul c r).symm
    rw [hc]
    change (Ideal.Quotient.mk I (c • r)) • (layerReduction I n x) =
      c • (Ideal.Quotient.mk I r • layerReduction I n x)
    rw [← (layerReduction I n).map_smulₛₗ, ← (layerReduction I n).map_smulₛₗ]
    rw [smul_assoc]
    exact ((I • (⊤ : Submodule R (I ^ n : Ideal R))).mkQ.restrictScalars k).map_smul c (r • x)

theorem layerFinite [IsNoetherianRing R] [FiniteDimensional k (R ⧸ I)] (n : ℕ) :
    FiniteDimensional k (Layer I n) := by
  letI : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  letI : Module.Finite (R ⧸ I) (Layer I n) :=
    Module.Finite.of_surjective (layerReduction I n)
      (I • (⊤ : Submodule R (I ^ n : Ideal R))).mkQ_surjective
  exact Module.Finite.trans (R ⧸ I) (Layer I n)

def layerIntoR (n : ℕ) : Layer I n →ₗ[k] (R ⧸ I ^ (n+1)) :=
  ((I • (⊤ : Submodule R (I ^ n : Ideal R))).liftQ
    ((I ^ (n+1) : Ideal R).mkQ.comp (I ^ n : Ideal R).subtype)
    (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk (I ^ (n+1)) x.val = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa only [Ideal.smul_eq_mul, pow_succ'] using
        (Submodule.mem_smul_top_iff I (I ^ n : Ideal R) x).mp hx)).restrictScalars k

def down (n : ℕ) : (R ⧸ I ^ (n+1)) →ₗ[k] (R ⧸ I ^ n) :=
  (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.le_succ n))).toLinearMap

theorem layerExact (n : ℕ) : LinearMap.range (layerIntoR I n : Layer I n →ₗ[k] _) =
    LinearMap.ker (down I n : _ →ₗ[k] (R ⧸ I ^ n)) := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := (I • (⊤ : Submodule R (I ^ n : Ideal R))).mkQ_surjective z
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr x.property
  · intro hq
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective q
    have hz := LinearMap.mem_ker.mp hq
    change Ideal.Quotient.mk (I ^ n) x = 0 at hz
    have hx : x ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact ⟨(I • (⊤ : Submodule R (I ^ n : Ideal R))).mkQ ⟨x,hx⟩, rfl⟩

theorem finite_ring_jets [IsNoetherianRing R] [FiniteDimensional k (R ⧸ I)] (n : ℕ) :
    FiniteDimensional k (R ⧸ I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    infer_instance
  | succ n ih =>
    letI := ih
    letI := layerFinite (k := k) I n
    letI := isNoetherian_of_range_eq_ker (layerIntoR I n) (down I n) (layerExact (k := k) I n)
    infer_instance

#print axioms layerFinite
#print axioms layerExact
#print axioms finite_ring_jets

end HigherReconstruction.CompletedBarFiniteRingJets
