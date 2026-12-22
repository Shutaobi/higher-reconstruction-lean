import HigherReconstruction.DiagonalConeMapping

/-! Pointwise and linear-map first-cell reads of the original module
cone differential, independently of the Hom-complex projection. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {M N : ModuleR Q} (f : Natural M N)

theorem actualCone_d_first_at (X : Q.Obj) (t : ℤ) (y : ((coneOf f).c X).X t) :
    (((coneOf f).c X).d t y).1 =
      (N.c X).d t y.1 + (f.atObj X).app (t+1) y.2 := rfl

theorem actualCone_d_first_linear (X : Q.Obj) (t : ℤ) :
    (LinearMap.fst Λ ((N.c X).X (t+1)) ((M.c X).X (t+1+1))).comp
        (((coneOf f).c X).d t) =
      ((N.c X).d t).comp (LinearMap.fst Λ ((N.c X).X t) ((M.c X).X (t+1))) +
        ((f.atObj X).app (t+1)).comp (LinearMap.snd Λ ((N.c X).X t) ((M.c X).X (t+1))) := by
  apply LinearMap.ext
  intro y
  exact actualCone_d_first_at f X t y

#print axioms actualCone_d_first_at
#print axioms actualCone_d_first_linear
end HigherReconstruction.DiagonalEnriched
