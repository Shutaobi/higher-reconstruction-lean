import HigherReconstruction.DiagonalRightCone

/-!
# Natural axis growth and exchange

Lifts the signed chain-level constructions to transformations of right
dg modules. The quasi-isomorphism at the third vertex is the explicit
cone retraction, rather than an assumed octahedral comparison.
-/

namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,w} Λ}
    {D E F : ModuleR Q}

def grow (D : ModuleR Q) (a b : Λ) : Natural (K D a) (K D (b*a)) where
  atObj X := DiagonalTriangle.grow (D.c X) a b
  natural n q t h f x := Prod.ext (map_smul (D.act n q t h f) b x.1).symm rfl

def retract (D : ModuleR Q) (a b : Λ) : Natural (coneOf (grow D a b)) (K D b) where
  atObj X := DiagonalTriangle.retract (D.c X) a b
  natural {X Y} n q t h f x := by
    apply Prod.ext
    · rfl
    · let u := D.act (n+1) q (t+1) (shifted h) f
      change a • u x.1.2 + u x.2.1 = u (a • x.1.2 + x.2.1)
      rw [map_add,map_smul]

theorem retract_quasi (D : ModuleR Q) (a b : Λ) : (retract D a b).QuasiIso :=
  fun X => (DiagonalTriangle.retract_cover (D.c X) a b).quasi

def swapAxes (D : ModuleR Q) (a b : Λ) : Natural (K (K D a) b) (K (K D b) a) where
  atObj X := DiagonalTriangle.swapAxes (D.c X) a b
  natural n q t h f x :=
    Prod.ext rfl (Prod.ext rfl (map_neg (D.act (n+1+1) q (t+1+1)
      (shifted (shifted h)) f) x.2.2).symm)

theorem swap_iso (D : ModuleR Q) (a b : Λ) : (swapAxes D a b).Iso :=
  fun X => DiagonalTriangle.swap_bij (D.c X) a b

def liftCone (a : Λ) (g : Natural D E) : Natural (K D a) (K E a) where
  atObj X := DiagonalTriangle.liftCone a (g.atObj X)
  natural n q t h f x :=
    Prod.ext (g.natural n q t h f x.1) (g.natural (n+1) q (t+1) (shifted h) f x.2)

theorem liftCone_iso (a : Λ) (g : Natural D E) (hg : g.Iso) : (liftCone a g).Iso :=
  fun X => DiagonalTriangle.liftCone_bij a (g.atObj X) (hg X)

variable (D : ModuleR Q)

def tensor : List Λ → ModuleR Q
  | [] => D
  | a :: s => K (tensor s) a

def slide (x : Λ) : (s : List Λ) → Natural (tensor (K D x) s) (K (tensor D s) x)
  | [] => Natural.id _
  | a :: s => (swapAxes (tensor D s) x a).comp (liftCone a (slide x s))

theorem slide_iso (x : Λ) (s : List Λ) : (slide D x s).Iso := by
  induction s with
  | nil => exact fun _ _ => Function.bijective_id
  | cons a s ih =>
    intro X n
    exact (swap_iso (tensor D s) x a X n).comp
      (liftCone_iso a (slide D x s) ih X n)

#print axioms retract_quasi
#print axioms swap_iso
#print axioms slide_iso
end
end HigherReconstruction.DiagonalRight
