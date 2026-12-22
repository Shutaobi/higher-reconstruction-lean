import HigherReconstruction.DiagonalConeMapping

/-! In the actual right-module cone, the outgoing second component
of the Hom differential is the negative of the differential in its
shifted degree. This is only a component identity. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

theorem actualCovariantCone_second_boundary {m q t : ℤ}
    (z : (maps P (coneOf f)).X m) (X : Q.Obj) (e : m+q=t) (x : (P.c X).X q) :
    (((maps P (coneOf f)).d m z).val X q (t+1) ⟨shifted e⟩ x).2 =
      -((M.c X).d (t+1) (z.val X q t ⟨e⟩ x).2 -
        twist (m+1) (z.val X (q+1) (t+1) ⟨by omega⟩ ((P.c X).d q x)).2) := by
  let y := z.val X (q+1) (t+1) ⟨by omega⟩ ((P.c X).d q x)
  have ht : (twist m y).2 = twist m y.2 :=
    twist_map (LinearMap.snd Λ ((N.c X).X (t+1)) ((M.c X).X (t+1+1))) m y
  calc
    _ = -((M.c X).d (t+1) (z.val X q t ⟨e⟩ x).2) - (twist m y).2 :=
      congrArg (fun w : ((coneOf f).c X).X (t+1) => w.2) (maps_d z X e x)
    _ = _ := by rw [ht,twist_succ]; abel

#print axioms actualCovariantCone_second_boundary
end HigherReconstruction.DiagonalEnriched
