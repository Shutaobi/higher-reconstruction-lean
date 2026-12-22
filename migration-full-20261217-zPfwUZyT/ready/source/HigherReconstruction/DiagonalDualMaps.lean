import HigherReconstruction.DiagonalDualColumns

/-!
# Chain-level finite free duality, natural in all Koszul transitions

The tensor-to-Hom realization intertwines the signed cone differential
with the actual graded commutator against the dual source differential.
The transition is literal precomposition by the generatorwise dual map.
-/

namespace HigherReconstruction.DiagonalDual

noncomputable section
open DiagonalPowerBoxes DiagonalTower DiagonalWeights MvPowerSeries

theorem signed_block {P : Type*} [AddCommGroup P] (n : ℤ) (a b c d e : P) :
    ((a - twist n b) + c) + twist (n+1+1) (-(d - twist (n+1) e)) =
      (a + twist (n+1) d) - twist n (b + twist (n+1) (c-e)) := by
  simp only [twist_succ]
  unfold twist
  split <;> abel

universe u v w t l
variable {A : Type u} {J : Type v} {S : Type w} {M : Type t} [CommRing A] [CommRing S]
    [Algebra (R A J) S] [AddCommGroup M] [Module S M] [Module (R A J) M]
    [IsScalarTower (R A J) S M] {E : Cochain.{max u v,l} (R A J)}
    (φ : ∀ n, E.X n →ₗ[R A J] Module.End S M)

def variableIn (A : Type u) [CommRing A] (S : Type w) [CommRing S] [Algebra (R A J) S] (i : J) :=
  algebraMap (R A J) S (X i)
def powerIn (A : Type u) [CommRing A] (S : Type w) [CommRing S] [Algebra (R A J) S]
    (r : ℕ) (i : J) := algebraMap (R A J) S ((X i)^(r+1))

theorem power_step (i : J) (r : ℕ) :
    powerIn A S (r+1) i = powerIn A S r i * variableIn A S i := by
  rw [powerIn, pow_succ, map_mul, powerIn, variableIn]

theorem realize_cons (r : ℕ) (i : J) (s : List J) (n : ℤ)
    (x : (koszul E r (i::s)).X n) (z : Src S M (i::s)) :
    realize φ r (i::s) n x z =
      realize φ r s n x.1 z.1 + twist (n+1) (realize φ r s (n+1) x.2 z.2) := by
  rw [← twist_apply]
  rfl

theorem realize_transition (r : ℕ) (s : List J) (n : ℤ)
    (x : (koszul E (r+1) s).X n) (z : Src S M s) :
    realize φ r s n ((restrictK E r s).app n x) z =
      realize φ (r+1) s n x (advance M (variableIn A S) s z) := by
  induction s generalizing n with
  | nil => rfl
  | cons i s ih =>
    rw [realize_cons, realize_cons]
    change realize φ r s n ((restrictK E r s).app n x.1) z.1 +
        twist (n+1) (realize φ r s (n+1) ((X i : R A J) • (restrictK E r s).app (n+1) x.2) z.2) =
      realize φ (r+1) s n x.1 (advance M (variableIn A S) s z.1) +
        twist (n+1) (realize φ (r+1) s (n+1) x.2
          (variableIn A S i • advance M (variableIn A S) s z.2))
    rw [ih, map_smul, LinearMap.smul_apply, ih, map_smul, variableIn,
      IsScalarTower.algebraMap_smul]

theorem realize_d (D : Module.End S M)
    (hD : ∀ n x z, φ (n+1) (E.d n x) z = D (φ n x z) - twist n (φ n x (D z)))
    (r : ℕ) (s : List J) (n : ℤ) (x : (koszul E r s).X n) (z : Src S M s) :
    realize φ r s (n+1) ((koszul E r s).d n x) z =
      D (realize φ r s n x z) - twist n (realize φ r s n x (dualD D (powerIn A S r) s z)) := by
  induction s generalizing n with
  | nil => exact hD n x z
  | cons i s ih =>
    rw [realize_cons, realize_cons, realize_cons]
    let d := dualD D (powerIn A S r) s
    let c := (X i : R A J)^(r+1)
    change realize φ r s (n+1) ((koszul E r s).d n x.1 + c • x.2) z.1 +
        twist (n+1+1) (realize φ r s (n+1+1) (-((koszul E r s).d (n+1) x.2)) z.2) =
      D (realize φ r s n x.1 z.1 + twist (n+1) (realize φ r s (n+1) x.2 z.2)) -
        twist n (realize φ r s n x.1 (d z.1) +
          twist (n+1) (realize φ r s (n+1) x.2 (algebraMap (R A J) S c • z.1 - d z.2)))
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_neg, LinearMap.neg_apply,
      ih, ih, map_add, twist_map, map_sub, map_smul, IsScalarTower.algebraMap_smul]
    exact signed_block _ _ _ _ _ _

#print axioms realize_transition
#print axioms realize_d

end
end HigherReconstruction.DiagonalDual

