import HigherReconstruction.DiagonalConeSlide
import HigherReconstruction.DiagonalIntegerSign

/-!
# Right dg actions, with naturality on every homogeneous arrow

The indices of `act` include the output degree and an arithmetic
equality to avoid transports across reassociations of integer sums.
In the intended source the arrows are genuine homogeneous Hom maps.
A right action must be bilinear, unital, associative and satisfy the
graded Leibniz equation. A transformation commutes with *all*
homogeneous arrows, not merely closed degree-zero maps.
-/

namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ]

structure Source (Λ : Type u) [CommRing Λ] where
  Obj : Type w
  arrows : Obj → Obj → Cochain.{u,v} Λ
  unit : ∀ X, (arrows X X).X 0
  mul : ∀ {X Y Z} q r, (arrows Y Z).X q → (arrows X Y).X r → (arrows X Z).X (q+r)

structure ModuleR (Q : Source.{u,v,w} Λ) where
  c : Q.Obj → Cochain.{u,v} Λ
  act : ∀ {X Y} n q t, n+q=t →
    (Q.arrows X Y).X q →ₗ[Λ] (c Y).X n →ₗ[Λ] (c X).X t
  unital : ∀ X n (x : (c X).X n), act n 0 n (add_zero n) (Q.unit X) x = x
  assoc : ∀ {X Y Z} n q r (x : (c Z).X n) (g : (Q.arrows Y Z).X q) (f : (Q.arrows X Y).X r),
    act (n+q) r (n+q+r) rfl f (act n q (n+q) rfl g x) =
      act n (q+r) (n+q+r) (add_assoc n q r).symm (Q.mul q r g f) x
  leibniz : ∀ {X Y} n q (x : (c Y).X n) (f : (Q.arrows X Y).X q),
    (c X).d (n+q) (act n q (n+q) rfl f x) =
      act (n+1) q (n+q+1) (by omega) f ((c Y).d n x) +
      twist n (act n (q+1) (n+q+1) (by omega) ((Q.arrows X Y).d q f) x)

variable {Q : Source.{u,v,w} Λ} {D E F : ModuleR Q}

structure Natural (D E : ModuleR Q) where
  atObj : ∀ X, Chain (D.c X) (E.c X)
  natural : ∀ {X Y} n q t (h : n+q=t) (f : (Q.arrows X Y).X q) (x : (D.c Y).X n),
    (atObj X).app t (D.act n q t h f x) = E.act n q t h f ((atObj Y).app n x)

def Natural.comp (g : Natural E F) (f : Natural D E) : Natural D F where
  atObj X := (g.atObj X).comp (f.atObj X)
  natural {X Y} n q t h a x :=
    (congrArg ((g.atObj X).app t) (f.natural n q t h a x)).trans
      (g.natural n q t h a ((f.atObj Y).app n x))

def Natural.id (D : ModuleR Q) : Natural D D where
  atObj X := Chain.id (D.c X)
  natural _ _ _ _ _ _ := rfl

def Natural.QuasiIso (g : Natural D E) : Prop := ∀ X, Quasi (g.atObj X)

def Natural.Iso (g : Natural D E) : Prop := ∀ X n, Function.Bijective ((g.atObj X).app n)

theorem Natural.Iso.quasi {g : Natural D E} (h : g.Iso) : g.QuasiIso :=
  fun X => DiagonalTriangle.bij_quasi _ _ (h X)

theorem shifted {n q t : ℤ} (h : n+q=t) : n+1+q=t+1 := by omega

theorem act_assoc {X Y Z : Q.Obj} (D : ModuleR Q) {n q r m t : ℤ}
    (h : n+q=m) (e : m+r=t) (u : n+(q+r)=t) (x : (D.c Z).X n)
    (g : (Q.arrows Y Z).X q) (f : (Q.arrows X Y).X r) :
    D.act m r t e f (D.act n q m h g x) = D.act n (q+r) t u (Q.mul q r g f) x := by
  subst h
  subst e
  exact D.assoc n q r x g f

theorem act_d {X Y : Q.Obj} (D : ModuleR Q) {n q t : ℤ}
    (h : n+q=t) (x : (D.c Y).X n) (f : (Q.arrows X Y).X q) :
    (D.c X).d t (D.act n q t h f x) =
      D.act (n+1) q (t+1) (shifted h) f ((D.c Y).d n x) +
      twist n (D.act n (q+1) (t+1) (by omega) ((Q.arrows X Y).d q f) x) := by
  subst t
  exact D.leibniz n q x f

#print axioms Natural.comp
#print axioms act_assoc
#print axioms act_d
end
end HigherReconstruction.DiagonalRight
