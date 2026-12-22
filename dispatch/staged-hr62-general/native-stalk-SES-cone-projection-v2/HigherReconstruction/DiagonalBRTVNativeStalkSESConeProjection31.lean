import HigherReconstruction.DiagonalBRTVSYStalkOrdinaryConeDegrees31
import HigherReconstruction.DiagonalTowerComplex

/-! The actual bounded cone of the first arrow of an ordinary short exact
sequence maps to the given quotient stalk. This is checked on the literal
two cone components, with no triangulated enhancement or S comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open DiagonalTower (Chain Cover Quasi)
universe u
variable {R : Type u} [CommRing R] {A B C : Coh R}
variable (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] C.M)

/-- The chain map is p on the target component, zero on the shifted source. -/
def ordinaryStalkConeProjection31 (hp₀ : ∀ a, p (i a) = 0) :
    Chain (ordinaryStalkCone31 i).cochain (object C).cochain where
  app n := ((StalkComplex.morphism p).app n).comp (LinearMap.fst R _ _)
  comm n x := by
    by_cases hn : n = -1
    · subst n
      change 0 = p (ordinaryStalkCone31_zero i ((ordinaryStalkCone31 i).cochain.d (-1) x))
      rw [ordinaryStalkCone31_d_read i x]
      exact (hp₀ _).symm
    · letI : Subsingleton ((object C).cochain.X (n+1)) :=
        StalkComplex.nonzero_degree_trivial C (n+1) (by omega)
      exact Subsingleton.elim _ _

theorem ordinaryStalkConeProjection_target31 (hp₀ : ∀ a, p (i a) = 0)
    (n : ℤ) (x : (object B).cochain.X n) :
    (ordinaryStalkConeProjection31 i p hp₀).app n (x,0) =
      (StalkComplex.morphism p).app n x := rfl

theorem ordinaryStalkConeProjection_zero31 (hp₀ : ∀ a, p (i a) = 0)
    (x : (ordinaryStalkCone31 i).cochain.X 0) :
    (ordinaryStalkConeProjection31 i p hp₀).app 0 x =
      p (ordinaryStalkCone31_zero i x) := rfl

theorem ordinaryStalkConeProjection_cover31 (hp₀ : ∀ a, p (i a) = 0)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hker : ∀ b, p b = 0 → ∃ a, i a = b) :
    Cover (ordinaryStalkConeProjection31 i p hp₀) := by
  constructor
  · intro n y
    by_cases hn : n = 0
    · subst n
      obtain ⟨x,hx⟩ := hp y
      refine ⟨(ordinaryStalkCone31_zero i).symm x, ?_⟩
      rw [ordinaryStalkConeProjection_zero31 i p hp₀, LinearEquiv.apply_symm_apply, hx]
    · letI : Subsingleton ((object C).cochain.X n) :=
        StalkComplex.nonzero_degree_trivial C n hn
      exact ⟨0, Subsingleton.elim _ _⟩
  · intro n x hx hproj
    by_cases h0 : n+1 = 0
    · have hn : n = -1 := by omega
      subst n
      have hp' : p (ordinaryStalkCone31_zero i x) = 0 :=
        (ordinaryStalkConeProjection_zero31 i p hp₀ x).symm.trans hproj
      obtain ⟨a,ha⟩ := hker (ordinaryStalkCone31_zero i x) hp'
      refine ⟨(ordinaryStalkCone31_minusOne i).symm a, ?_, ?_⟩
      · exact (ordinaryStalkCone31_zero i).injective
          ((ordinaryStalkCone31_d_minusOne i a).trans ha)
      · letI : Subsingleton ((object C).cochain.X (-1)) :=
          StalkComplex.nonzero_degree_trivial C (-1) (by decide)
        exact Subsingleton.elim _ _
    · by_cases hm : n+1 = -1
      · have hn : n = -2 := by omega
        subst n
        have hx' : (ordinaryStalkCone31 i).cochain.d (-1) x = 0 := hx
        have hzero : i (ordinaryStalkCone31_minusOne i x) = 0 := by
          rw [← ordinaryStalkCone31_d_read i x, hx', map_zero]
        have hslot : ordinaryStalkCone31_minusOne i x = 0 :=
          hi (hzero.trans (map_zero i).symm)
        have hx₀ : x = 0 :=
          (ordinaryStalkCone31_minusOne i).injective
            (hslot.trans (map_zero (ordinaryStalkCone31_minusOne i)).symm)
        exact ⟨0, (map_zero _).trans hx₀.symm, map_zero _⟩
      · letI := ordinaryStalkCone31_outside i (n+1) hm h0
        exact ⟨0, Subsingleton.elim _ _, map_zero _⟩

theorem ordinaryStalkConeProjection_quasi31 (hp₀ : ∀ a, p (i a) = 0)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hker : ∀ b, p b = 0 → ∃ a, i a = b) :
    Quasi (ordinaryStalkConeProjection31 i p hp₀) :=
  (ordinaryStalkConeProjection_cover31 i p hp₀ hi hp hker).quasi

#print axioms ordinaryStalkConeProjection31
#print axioms ordinaryStalkConeProjection_target31
#print axioms ordinaryStalkConeProjection_zero31
#print axioms ordinaryStalkConeProjection_cover31
#print axioms ordinaryStalkConeProjection_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
