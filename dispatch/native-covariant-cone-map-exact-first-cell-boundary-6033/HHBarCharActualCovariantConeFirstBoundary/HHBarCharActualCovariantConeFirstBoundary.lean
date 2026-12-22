import HigherReconstruction.DiagonalConeMapping

/-! The first component of the differential in the actual covariant
Hom into a right-module cone. The coupling is the original cone arrow. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

theorem actualCovariantCone_first_boundary {m q t : ℤ}
    (z : (maps P (coneOf f)).X m) (X : Q.Obj) (e : m+q=t) (x : (P.c X).X q) :
    (((maps P (coneOf f)).d m z).val X q (t+1) ⟨shifted e⟩ x).1 =
      (N.c X).d t (z.val X q t ⟨e⟩ x).1 +
        (f.atObj X).app (t+1) (z.val X q t ⟨e⟩ x).2 -
        twist m (z.val X (q+1) (t+1) ⟨by omega⟩ ((P.c X).d q x)).1 := by
  let y := z.val X (q+1) (t+1) ⟨by omega⟩ ((P.c X).d q x)
  have ht : (twist m y).1 = twist m y.1 :=
    twist_map (LinearMap.fst Λ ((N.c X).X (t+1)) ((M.c X).X (t+1+1))) m y
  calc
    _ = (N.c X).d t (z.val X q t ⟨e⟩ x).1 + (f.atObj X).app (t+1) (z.val X q t ⟨e⟩ x).2 -
          (twist m y).1 :=
      congrArg (fun w : ((coneOf f).c X).X (t+1) => w.1) (maps_d z X e x)
    _ = _ := by rw [ht]

#print axioms actualCovariantCone_first_boundary
end HigherReconstruction.DiagonalEnriched
