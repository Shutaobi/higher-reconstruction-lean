import HigherReconstruction.DiagonalRightAction

/-!
# Mapping cones and scalar cones of actual right dg modules
-/

namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,w} Λ}
    {D E F : ModuleR Q}

def sumAction (D E : ModuleR Q) {X Y : Q.Obj} (n q t : ℤ) (h : n+q=t) :
    (Q.arrows X Y).X q →ₗ[Λ]
      (((E.c Y).X n × (D.c Y).X (n+1)) →ₗ[Λ] ((E.c X).X t × (D.c X).X (t+1))) where
  toFun f := (E.act n q t h f).prodMap (D.act (n+1) q (t+1) (shifted h) f)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (DFunLike.congr_fun (map_add (E.act n q t h) f g) x.1)
      (DFunLike.congr_fun (map_add (D.act (n+1) q (t+1) (shifted h)) f g) x.2)
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (DFunLike.congr_fun (map_smul (E.act n q t h) c f) x.1)
      (DFunLike.congr_fun (map_smul (D.act (n+1) q (t+1) (shifted h)) c f) x.2)

theorem twist_pair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (n : ℤ) (x : M) (y : N) : twist n (x,y) = (twist n x,twist n y) := by
  unfold twist
  split <;> rfl

def coneOf (e : Natural D E) : ModuleR Q where
  c X := DiagonalTriangle.mappingCone (e.atObj X)
  act := sumAction D E
  unital X n x := Prod.ext (E.unital X n x.1) (D.unital X (n+1) x.2)
  assoc n q r x g f :=
    Prod.ext (E.assoc n q r x.1 g f)
      (act_assoc D (shifted (rfl : n+q=n+q)) (shifted (rfl : n+q+r=n+q+r))
        (shifted (add_assoc n q r).symm) x.2 g f)
  leibniz {X Y} n q x f := by
    let a := (Q.arrows X Y).d q f
    let y := E.act n (q+1) (n+q+1) (by omega) a x.1
    let z := D.act (n+1) (q+1) (n+q+1+1) (by omega) a x.2
    change _ = _ + twist n (y,z)
    rw [twist_pair]
    apply Prod.ext
    · change (E.c X).d (n+q) (E.act n q (n+q) rfl f x.1) +
        (e.atObj X).app (n+q+1) (D.act (n+1) q (n+q+1) (by omega) f x.2) =
        E.act (n+1) q (n+q+1) (by omega) f ((E.c Y).d n x.1 + (e.atObj Y).app (n+1) x.2) +
        twist n y
      rw [E.leibniz,e.natural,map_add]
      exact add_right_comm _ _ _
    · change -(D.c X).d (n+q+1) (D.act (n+1) q (n+q+1) (by omega) f x.2) =
        D.act (n+1+1) q (n+q+1+1) (by omega) f (-(D.c Y).d (n+1) x.2) + twist n z
      rw [act_d,neg_add,twist_succ,map_neg,neg_neg]

def scale (D : ModuleR Q) (a : Λ) : Natural D D where
  atObj _ := {
    app _ := a • LinearMap.id
    comm _ x := map_smul _ _ x }
  natural n q t h f x := (map_smul (D.act n q t h f) a x).symm

abbrev K (D : ModuleR Q) (a : Λ) := coneOf (scale D a)

theorem K_fiber (D : ModuleR Q) (a : Λ) (X : Q.Obj) :
    (K D a).c X = cone (D.c X) a := rfl

#print axioms coneOf
#print axioms K_fiber
end
end HigherReconstruction.DiagonalRight
