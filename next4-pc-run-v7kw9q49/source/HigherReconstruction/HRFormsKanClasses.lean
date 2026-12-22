import HigherReconstruction.OddRoofDRRecognition

/-! Elementary definitions in the existing presheaf presentation.
A simplex of the ith horn is exactly a map missing at least one vertex
other than i. The n+1 parameter includes both one-dimensional horns and
excludes a spurious 0-dimensional horn. Connected components of Fun(X,Z)
are the equivalence closure of the actual Δ¹ homotopies.
See Kerodon 3.1.5.4 (https://kerodon.net/tag/00TR, part 1),
Definition 3.1.7.12 (https://kerodon.net/tag/00UA). -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.Whitehead
variable {X Y Z : SetData}
set_option maxHeartbeats 370000

def inside {n m : ℕ} (i : Fin (n+2)) (t : Delta m (n+1)) : Prop :=
  ∃ j, j ≠ i ∧ ∀ a, t a ≠ j

theorem inside_pre {n r m : ℕ} {i : Fin (n+2)} {t : Delta m (n+1)}
    (ht : inside i t) (u : Delta r m) : inside i (t.comp u) := by
  obtain ⟨j,ne,h⟩ := ht
  exact ⟨j,ne,fun a => h (u a)⟩

structure Horn (Z : SetData) (n : ℕ) (i : Fin (n+2)) where
  app : ∀ m (t : Delta m (n+1)), inside i t → Z.obj m
  natural : ∀ {r m} (t : Delta m (n+1)) (h : inside i t) (u : Delta r m),
    Z.pull u (app m t h) = app r (t.comp u) (inside_pre h u)

def Kan (Z : SetData) : Prop :=
  ∀ n i (h : Horn Z n i), ∃ z : Z.obj (n+1),
    ∀ m (t : Delta m (n+1)) (ht : inside i t), Z.pull t z = h.app m t ht

def edge (f g : Map X Z) : Prop := Nonempty (Homotopy f g)
def relation (X Z : SetData) : Setoid (Map X Z) where
  r := Relation.EqvGen edge
  iseqv := ⟨fun f => .refl f,fun h => .symm _ _ h,fun a b => .trans _ _ _ a b⟩

abbrev Classes (X Z : SetData) := Quotient (relation X Z)
def cls (f : Map X Z) : Classes X Z := Quotient.mk _ f

theorem cls_iff (f g : Map X Z) :
    cls f = cls g ↔ Relation.EqvGen edge f g :=
  by
    refine ⟨Quotient.exact, ?_⟩
    intro h
    exact @Quotient.sound _ (relation X Z) f g h

theorem cls_edge {f g : Map X Z} (h : edge f g) : cls f = cls g :=
  (cls_iff f g).mpr (.rel _ _ h)

def pre (f : Map X Y) {a b : Map Y Z} (h : Homotopy a b) :
    Homotopy (a.after f) (b.after f) where
  app n x := h.app n (f.app n x)
  natural u x t := by rw [h.natural,f.natural]
  atZero n x := h.atZero n (f.app n x)
  atOne n x := h.atOne n (f.app n x)

def post (g : Map Y Z) {a b : Map X Y} (h : Homotopy a b) :
    Homotopy (g.after a) (g.after b) where
  app n x t := g.app n (h.app n x t)
  natural u x t := by rw [g.natural,h.natural]
  atZero n x := congrArg (g.app n) (h.atZero n x)
  atOne n x := congrArg (g.app n) (h.atOne n x)

theorem pre_rel (f : Map X Y) {a b : Map Y Z} (h : Relation.EqvGen edge a b) :
    Relation.EqvGen edge (a.after f) (b.after f) := by
  induction h with
  | rel _ _ e => exact .rel _ _ (Nonempty.map (pre f) e)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih hj => exact .trans _ _ _ ih hj

def preClasses (f : Map X Y) (Z : SetData) : Classes Y Z → Classes X Z :=
  Quotient.map (fun a => a.after f) (fun _ _ h => pre_rel f h)

theorem pre_cls (f : Map X Y) (a : Map Y Z) : preClasses f Z (cls a) = cls (a.after f) := rfl

/-- Kerodon Definition 3.1.7.12, in the fixed universe. -/
def Weak (f : Map X Y) : Prop := ∀ Z, Kan Z → Function.Bijective (preClasses f Z)

#print axioms inside_pre
#print axioms cls_iff
#print axioms pre_rel
#print axioms pre_cls
#print axioms Weak

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.Whitehead
end
