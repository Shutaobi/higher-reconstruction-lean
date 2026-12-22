import HigherReconstruction.HHBarCharActualConeFirstDifferentialRead

/-! Read the covariant first-cell boundary only after separating the
actual module's pointwise differential from the cochain formula. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

private theorem firstAfterTwist (X : Q.Obj) (t m : ℤ)
    (a : ((coneOf f).c X).X t) (b : ((coneOf f).c X).X (t+1)) :
    ((((coneOf f).c X).d t a) - twist m b).1 =
      (N.c X).d t a.1 + (f.atObj X).app (t+1) a.2 - twist m b.1 := by
  have hs : ((((coneOf f).c X).d t a) - twist m b).1 =
      (((coneOf f).c X).d t a).1 - (twist m b).1 := rfl
  have ht : (twist m b).1 = twist m b.1 :=
    twist_map (LinearMap.fst Λ ((N.c X).X (t+1)) ((M.c X).X (t+1+1))) m b
  exact hs.trans (congrArg₂ (fun u v : (N.c X).X (t+1) => u-v) (actualCone_d_first_at f X t a) ht)

theorem actualCovariantCone_first_boundary {m q t : ℤ}
    (z : (maps P (coneOf f)).X m) (X : Q.Obj) (e : m+q=t) (x : (P.c X).X q) :
    let a : ((coneOf f).c X).X t := z.val X q t ⟨e⟩ x
    let b : ((coneOf f).c X).X (t+1) := z.val X (q+1) (t+1) ⟨by omega⟩ ((P.c X).d q x)
    (((maps P (coneOf f)).d m z).val X q (t+1) ⟨shifted e⟩ x).1 =
      (N.c X).d t a.1 + (f.atObj X).app (t+1) a.2 - twist m b.1 := by
  let a := z.val X q t ⟨e⟩ x
  let b := z.val X (q+1) (t+1) ⟨by omega⟩ ((P.c X).d q x)
  have hz : (((maps P (coneOf f)).d m z).val X q (t+1) ⟨shifted e⟩ x).1 =
      ((((coneOf f).c X).d t a) - twist m b).1 :=
    congrArg (fun w : ((coneOf f).c X).X (t+1) => w.1) (maps_d z X e x)
  exact hz.trans (firstAfterTwist f X t m a b)

#print axioms actualCovariantCone_first_boundary
end HigherReconstruction.DiagonalEnriched
