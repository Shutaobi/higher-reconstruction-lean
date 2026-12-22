import HigherReconstruction.DiagonalOrthogonalSolution

/-! Promote the actual Solution homotopy to the native right-balanced
degree -1 Hom carrier. Its signed differential is read on every
original object and degree slot, not only on the test unit. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.Solution

open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
  {P M N : ModuleR Q} {r : Natural P N} {p : Natural M N}
  (σ : Solution r p)

def nativeHomotopyFamily : Family P N (-1) :=
  fun X i j e => by
    have he := e.down
    obtain ⟨rfl⟩ : j+1=i := by omega
    exact σ.H X j

def nativeBalancedHomotopy : (maps P N).X (-1) :=
  ⟨nativeHomotopyFamily σ, by
    intro X Z q r s t m a b c e g x
    obtain ⟨rfl⟩ : t+1=q := by omega
    obtain ⟨rfl⟩ : m+1=s := by omega
    exact σ.natural e g x⟩

theorem nativeBalancedHomotopy_apply (X : Q.Obj) (j : ℤ)
    (z : (P.c X).X (j+1)) :
    (nativeBalancedHomotopy σ).val X (j+1) j ⟨by omega⟩ z = σ.H X j z := rfl

theorem nativeBalancedHomotopy_d_apply (X : Q.Obj) (j : ℤ)
    (z : (P.c X).X (j+1)) :
    ((maps P N).d (-1) (nativeBalancedHomotopy σ)).val X (j+1) (j+1) ⟨by omega⟩ z =
      (r.atObj X).app (j+1) z - (p.atObj X).app (j+1) ((σ.lift.atObj X).app (j+1) z) := by
  calc
    _ = (N.c X).d j ((nativeBalancedHomotopy σ).val X (j+1) j ⟨by omega⟩ z) -
        twist (-1) ((nativeBalancedHomotopy σ).val X ((j+1)+1) (j+1)
          ⟨by omega⟩ ((P.c X).d (j+1) z)) :=
      maps_d (nativeBalancedHomotopy σ) X (show (-1 : ℤ)+(j+1)=j by omega) z
    _ = _ := by
      rw [nativeBalancedHomotopy_apply σ X j z,
        nativeBalancedHomotopy_apply σ X (j+1) ((P.c X).d (j+1) z)]
      simp only [twist, if_neg (by decide : ¬(-1 : ℤ)%2=0), sub_neg_eq_add]
      exact (σ.eqn X j z).symm

#print axioms nativeBalancedHomotopy_apply
#print axioms nativeBalancedHomotopy_d_apply
end HigherReconstruction.DiagonalEnriched.Solution
