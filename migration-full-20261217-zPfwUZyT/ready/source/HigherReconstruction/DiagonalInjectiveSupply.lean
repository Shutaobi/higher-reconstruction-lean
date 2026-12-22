import HigherReconstruction.DiagonalInjectiveCriterion

/-!
# From one-step coinduction to the input for a split cobar construction

The retraction is a chain map of underlying complexes only; right
linearity of the retraction would be a substantially stronger condition.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

def zeroEnd (P : ModuleR Q) : Natural P P where
  atObj X := {
    app _ := 0
    comm n _ := map_zero ((P.c X).d n) }
  natural _ _ _ _ _ _ := (map_zero _).symm

theorem KInjective.orthogonal (h : KInjective J) : RightOrthogonal J := by
  intro P hp n z hz
  have hi : (zeroEnd P).QuasiIso := by
    intro X
    constructor
    · intro m y hy
      obtain ⟨a,ha⟩ := hp X m y hy
      exact ⟨0,map_zero _,a,(zero_add _).trans ha⟩
    · exact fun m x hx _ => hp X m x hx
  obtain ⟨x,_,a,ha⟩ := (h P P (zeroEnd P) hi).lift n z hz
  have he : (before (zeroEnd P) J).app (n+1) x = 0 := by
    apply graded_ext
    intro X q t e y
    exact map_zero (x.val X q t ⟨e⟩)
  rw [he,zero_add] at ha
  exact ⟨a,ha⟩

structure Injection (M : ModuleR Q) where
  J : ModuleR Q
  good : RightOrthogonal J
  i : Natural M J
  r : ∀ X, Chain (J.c X) (M.c X)
  retract : ∀ X n x, (r X).app n ((i.atObj X).app n x) = x

abbrev Supply (Q : Source.{u,v,0} Λ) := ∀ M : ModuleR Q, Injection M

#print axioms KInjective.orthogonal
#print axioms Injection
end
end HigherReconstruction.DiagonalEnriched
