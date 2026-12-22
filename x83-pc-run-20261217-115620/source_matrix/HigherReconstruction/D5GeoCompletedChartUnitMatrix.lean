import HigherReconstruction.D5GeoCompletedChartUnitBySplit
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-! Read the localized endomorphisms of the selected structural summand
as the diagonal coefficient of the same localized End(T). These two
tests clear denominators in the matrix-localization map itself. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
open CategoryTheory
universe u v
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

variable (R : Type u) [CommRing R] {C : Type v}
  [Category.{u} C] [Preadditive C] [Linear R C] {L X : C}
  (j : L ⟶ X) (p : X ⟶ L) (h : j ≫ p = 𝟙 L)

def lineIn : End L →ₗ[R] End X :=
  (Linear.leftComp R X p).comp (Linear.rightComp R L j)

def lineOut : End X →ₗ[R] End L :=
  (Linear.leftComp R L j).comp (Linear.rightComp R X p)

def lineMark : End X := p ≫ j

local notation "ι" => (lineIn R j p)
local notation "π" => (lineOut R j p)
local notation "ε" => (lineMark j p)

include h in
theorem lineOut_in (x : End L) : π (ι x) = x := by
  change j ≫ (p ≫ x ≫ j) ≫ p = x
  exact compress_insert j p h x

include h in
theorem lineIn_injective : Function.Injective ι :=
  Function.LeftInverse.injective (lineOut_in R j p h)

theorem lineIn_out (x : End X) : ι (π x) = ε * x * ε := by
  change p ≫ (j ≫ x ≫ p) ≫ j = _
  simp only [lineMark,End.mul_def,Category.assoc]

include h in
theorem lineIn_fixed (x : End L) : ε * ι x * ε = ι x := by
  rw [←lineIn_out R j p, lineOut_in R j p h]

theorem lineIn_scalar (r : R) : ι (algebraMap R (End L) r) = r • ε := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul]
  change r • ((p ≫ 𝟙 L ≫ j) : End X) = r • ε
  rw [Category.id_comp,lineMark]

section Matrix
variable {T : Type u} [CommRing T] {n : ℕ}

theorem diagonal_sandwich (k : Fin n) (x : Matrix (Fin n) (Fin n) T) :
    Matrix.single k k 1 * x * Matrix.single k k 1 = Matrix.single k k (x k k) := by
  ext a b
  by_cases hb : b = k
  · subst b
    by_cases ha : a = k
    · subst a
      rw [Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,mul_one,one_mul,
        Matrix.single_apply_same]
    · rw [Matrix.mul_single_apply_same,Matrix.single_mul_apply_of_ne (1:T) k k a k ha x,
        zero_mul,Matrix.single_apply_of_row_ne ha.symm]
  · rw [Matrix.mul_single_apply_of_ne (1:T) k k a b hb (Matrix.single k k 1 * x),Matrix.single_apply_of_col_ne _ _ hb.symm]
end Matrix

variable {R} (S : Submonoid R) {n : ℕ} (k : Fin n)
  (z : End X →ₐ[R] Matrix (Fin n) (Fin n) (Localization S))
local notation "F" => (Algebra.linearMap R (End L))
local notation "G" => (Algebra.linearMap R (Localization S))

def lineCoefficient : End L →ₗ[R] Localization S :=
  (Matrix.entryLinearMap R (Localization S) k k).comp (z.toLinearMap.comp ι)

local notation "d" => (lineCoefficient j p S k z)
variable (mark : z ε = Matrix.single k k 1)

include mark in
theorem lineCoefficient_scalar (r : R) : d (F r) = G r := by
  change z (ι (algebraMap R (End L) r)) k k = algebraMap R (Localization S) r
  rw [lineIn_scalar,map_smul,mark]
  change r • (Matrix.single k k (1 : Localization S)) k k = _
  rw [Matrix.single_apply_same,Algebra.smul_def,mul_one]

include h mark in
theorem matrix_lineIn (x : End L) : z (ι x) = Matrix.single k k (d x) := by
  change z (ι x) = Matrix.single k k ((z (ι x)) k k)
  have fix := congrArg z (lineIn_fixed R j p h x)
  rw [map_mul,map_mul,mark] at fix
  exact fix.symm.trans (diagonal_sandwich k _)

include mark in
theorem unit_zero_clear (a : R) (az : F a = 0) : ∃ s : S, (s:R) • a = 0 := by
  have e : G a = G 0 := by
    rw [←lineCoefficient_scalar j p S k z mark a,az,map_zero,map_zero]
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists S G).mp e
  have hs' : (s:R) • a = (s:R) • (0:R) := hs
  exact ⟨s,hs'.trans (smul_zero _)⟩

variable [IsLocalizedModule S z.toLinearMap]

include h mark in
theorem unit_fraction_clear (x : End L) :
    ∃ (s : S) (a : R), F a = (s:R) • x := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj S G (d x)
  have hs' : (s:R) • d x = G a := hs
  have zr : z (ι (F a)) = z (ι ((s:R) • x)) := by
    rw [matrix_lineIn j p h S k z mark (F a),
      matrix_lineIn j p h S k z mark ((s:R) • x),
      lineCoefficient_scalar j p S k z mark a,map_smul,hs']
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S z.toLinearMap).mp zr
  have ht' : (t:R) • ι (F a) = (t:R) • ι ((s:R) • x) := ht
  refine ⟨t*s,(t:R)*a,lineIn_injective R j p h ?_⟩
  change ι (F ((t:R) • a)) = ι (((t*s:S):R) • x)
  rw [map_smul F,map_smul ι,map_smul ι, Submonoid.coe_mul,mul_smul]
  rw [map_smul ι] at ht'
  exact ht'

#print axioms lineOut_in
#print axioms lineIn_fixed
#print axioms diagonal_sandwich
#print axioms matrix_lineIn
#print axioms unit_zero_clear
#print axioms unit_fraction_clear
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
