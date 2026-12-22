import HigherReconstruction.ExteriorCoordinates
import HigherReconstruction.CompletedDiagonalCliffordMap
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Module.Projective

/-!
# Constructed finite bases for the Clifford source and endomorphism target

The exterior basis is assembled recursively through the proved split-axis
equivalence. The mixed Clifford basis then follows from Mathlib's
change-of-form linear equivalence, not an assumed equality of ranks.
-/

namespace HigherReconstruction.ExteriorFiniteBasis

open CompletedDiagonalOperators ExteriorCoordinates CompletedDiagonalCliffordMap

noncomputable section

def Idx : ℕ → Type
  | 0 => PUnit
  | n + 1 => Idx n ⊕ Idx n

instance idxFintype (n : ℕ) : Fintype (Idx n) :=
  match n with
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := idxFintype n; inferInstanceAs (Fintype (Idx n ⊕ Idx n))

theorem card_idx (n : ℕ) : Fintype.card (Idx n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n h =>
    change Fintype.card (Idx n ⊕ Idx n) = 2 ^ (n + 1)
    rw [Fintype.card_sum, h, pow_succ, Nat.mul_two]

def exteriorFinBasis (R : Type*) [CommRing R] :
    (n : ℕ) → Module.Basis (Idx n) R (Ext R (Fin n → R))
  | 0 => (Module.Basis.singleton PUnit R).map (exteriorZero R (Fin 0 → R)).symm.toLinearEquiv
  | n + 1 =>
    let e := (exteriorCongr (finSplit R n)).toLinearEquiv.trans ExteriorSplit.equiv
    ((exteriorFinBasis R n).prod (exteriorFinBasis R n)).map e.symm

def exteriorPiBasis (R : Type*) [CommRing R] (I : Type*) [Fintype I] :
    Module.Basis (Idx (Fintype.card I)) R (Ext R (I → R)) :=
  (exteriorFinBasis R _).map (exteriorCongr (piCongr R (Fintype.equivFin I).symm)).toLinearEquiv

abbrev PairIdx (I : Type*) := I ⊕ (Unit × I)

def pairBasis (R : Type*) [CommRing R] (I : Type*) [Fintype I] :
    Module.Basis (PairIdx I) R (Pair R (I → R)) := by
  classical
  let e := Pi.basisFun R I
  exact e.prod (e.linearMap (Module.Basis.singleton Unit R))

theorem pair_idx_card (I : Type*) [Fintype I] :
    Fintype.card (PairIdx I) = Fintype.card I + Fintype.card I := by
  simp [PairIdx]

def mixedBasis {R : Type*} [CommRing R] (I : Type*) [Fintype I]
    (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R)) :
    Module.Basis (Idx (Fintype.card (PairIdx I))) R (Mixed u H) :=
  (exteriorPiBasis R _).map
    ((KoszulWick.symbol (mixedBilin u H)).trans
      (exteriorCongr (pairBasis R I).equivFun).toLinearEquiv).symm

theorem equal_basis_card (I : Type*) [Fintype I] :
    Fintype.card (Idx (Fintype.card (PairIdx I))) =
      Fintype.card (Idx (Fintype.card I) × Idx (Fintype.card I)) := by
  rw [Fintype.card_prod, card_idx, card_idx, pair_idx_card, pow_add]

/-- A surjection between two explicitly based modules of equal finite rank
is injective. The proof uses a projective right inverse and matrix
direct-finiteness over a commutative ring; it does not assume R is a field. -/
theorem injective_of_equal_basis_card {R A B K L : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Fintype K] [Fintype L] (b : Module.Basis K R A) (c : Module.Basis L R B)
    (h : Fintype.card K = Fintype.card L) (f : A →ₗ[R] B)
    (hf : Function.Surjective f) : Function.Injective f := by
  classical
  let e := (b.reindex (Fintype.equivOfCardEq h)).equivFun.trans c.equivFun.symm
  let g : Module.End R B := f.comp e.symm.toLinearMap
  letI := Module.Free.of_basis c
  have hg : Function.Surjective g := hf.comp e.symm.surjective
  obtain ⟨r, hr⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  have hgr : g * r = (1 : Module.End R B) := hr
  let M := algEquivMatrix c
  have hmatrix : M g * M r = 1 := by
    rw [← map_mul, hgr, map_one]
  have hrg : r * g = (1 : Module.End R B) := M.injective (by
    rw [map_mul, map_one]
    exact Matrix.mul_eq_one_comm.mp hmatrix)
  intro x y hxy
  apply e.injective
  have h1 (z : A) : (r * g) (e z) = e z := by rw [hrg, Module.End.one_apply]
  have h2 (z : A) : (r * g) (e z) = r (f z) := by
    rw [Module.End.mul_apply]
    change r (f (e.symm (e z))) = _
    rw [e.symm_apply_apply]
  rw [← h1 x, ← h1 y, h2, h2, hxy]

#print axioms exteriorFinBasis
#print axioms mixedBasis
#print axioms equal_basis_card
#print axioms injective_of_equal_basis_card

end

end HigherReconstruction.ExteriorFiniteBasis

