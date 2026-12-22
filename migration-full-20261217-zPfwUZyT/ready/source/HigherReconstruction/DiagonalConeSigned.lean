import HigherReconstruction.DiagonalConeGluing

/-! # Explicit signed Hom-cone identification -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
namespace Cells
variable (f : Natural M N) (J : ModuleR Q)


theorem twist_val (n : ℤ) {m : ℤ} (w : (maps M J).X m) (X : Q.Obj)
    (e : m+q=t) (a : (M.c X).X q) :
    (twist n w).val X q t ⟨e⟩ a = twist n (w.val X q t ⟨e⟩ a) := by
  unfold twist; split <;> rfl

theorem join_d (n : ℤ) (u : (maps N J).X (n+1)) (v : (maps M J).X n) :
    (maps (coneOf f) J).d (n+1) (join f J n (u,v)) =
    join f J (n+1) ((maps N J).d (n+1) u,(maps M J).d n v -
      twist (n+1) ((before f J).app (n+1) u)) := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : n+1+q+1=t := by omega
  rw [maps_d _ X rfl,join_eq,join_eq,join_eq]
  let t := n+1+q
  change (J.c X).d t (u.val X q t ⟨rfl⟩ x.1 + v.val X (q+1) t ⟨by dsimp [t];omega⟩ x.2) -
      twist (n+1) (u.val X (q+1) (t+1) ⟨by dsimp [t];omega⟩
        ((N.c X).d q x.1 + (f.atObj X).app (q+1) x.2) +
        v.val X (q+1+1) (t+1) ⟨by dsimp [t];omega⟩ (-(M.c X).d (q+1) x.2)) =
    ((maps N J).d (n+1) u).val X q (t+1) ⟨e⟩ x.1 +
      (((maps M J).d n v).val X (q+1) (t+1) ⟨by dsimp [t];omega⟩ x.2 -
      (twist (n+1) ((before f J).app (n+1) u)).val X (q+1) (t+1) ⟨by dsimp [t];omega⟩ x.2)
  rw [maps_d u X (show n+1+q=t from rfl), maps_d v X (show n+(q+1)=t by dsimp [t];omega),
    twist_val, before_apply,map_add,map_add,map_neg,twist_succ,twist_succ,twist_succ]
  unfold twist
  split <;> abel

end Cells
namespace Cells
variable (f : Natural M M) (J : ModuleR Q)

def sign (n : ℤ) : Module.End Λ ((fiber (before f J)).X n) where
  toFun z := (z.1,twist (n+1) z.2)
  map_add' z w := by
    apply Prod.ext; · rfl
    change twist (n+1) (z.2+w.2) = twist (n+1) z.2 + twist (n+1) w.2
    unfold twist;split <;> abel
  map_smul' a z := by
    apply Prod.ext; · rfl
    change twist (n+1) (a • z.2) = a • twist (n+1) z.2
    unfold twist;split <;> simp

theorem sign_bij (n : ℤ) : Function.Bijective (sign f J n) := by
  suffices Function.Involutive (sign f J n) from this.bijective
  intro z
  apply Prod.ext; · rfl
  change twist (n+1) (twist (n+1) z.2) = z.2
  unfold twist; split <;> simp

def glue : Chain (fiber (before f J)) (tail (maps (coneOf f) J)) where
  app n := (join f J n).comp (sign f J n)
  comm n z := by
    change (maps (coneOf f) J).d (n+1) (join f J n (z.1,twist (n+1) z.2)) =
      join f J (n+1) ((maps M J).d (n+1) z.1,
        twist (n+1+1) ((before f J).app (n+1) z.1 - (maps M J).d n z.2))
    rw [join_d,twist_map,twist_succ (n+1)]
    apply congrArg (join f J (n+1))
    apply Prod.ext; · rfl
    dsimp
    unfold twist
    split <;> abel

theorem glue_bij (n : ℤ) : Function.Bijective ((glue f J).app n) :=
  (join_bij f J n).comp (sign_bij f J n)

#print axioms join_d
#print axioms glue_bij
end Cells
end
end HigherReconstruction.DiagonalEnriched
