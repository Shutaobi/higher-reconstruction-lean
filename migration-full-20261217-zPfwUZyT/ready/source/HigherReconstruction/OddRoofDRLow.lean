import HigherReconstruction.OddRoofDRWindows

/-! Low-dimensional restrictions of the filtered simplicial theorem. See
SCOPE for the Kan and Whitehead inputs when reading homotopy equivalence
weakly; no computable homotopy inverse is claimed. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
open HigherReconstruction.DiagonalTower (Cochain Chain Quasi)
variable {M r s p q : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

namespace Shift.DR
set_option maxHeartbeats 1800000

section
/-! What is used of a simplicial homotopy equivalence, before passage
to components. Faces are typed actual simplices, not a reachability
predicate. A vertex homotopy is one edge, in either convention for t₀. -/


structure Sketch where
  V : Type
  E : V → V → Type

namespace Sketch

variable {X Y : Sketch} {f : X.V → Y.V}

def Linked (X : Sketch) : X.V → X.V → Prop :=
  Relation.EqvGen (fun x y => Nonempty (X.E x y))

def Covers (f : X.V → Y.V) := ∀ x y, X.E x y → Y.E (f x) (f y)

structure Return (f : X.V → Y.V) where
  forward : Covers (X:=X) (Y:=Y) f
  back : Y.V → X.V
  reverse : Covers (X:=Y) (Y:=X) back
  unit : ∀ x, X.E x (back (f x)) ⊕ X.E (back (f x)) x
  counit : ∀ y, Y.E y (f (back y)) ⊕ Y.E (f (back y)) y

theorem carry (h : Covers (X:=X) (Y:=Y) f) {x y : X.V} (v : X.Linked x y) :
    Y.Linked (f x) (f y) := by
  induction v with
  | rel a b e => exact .rel _ _ (e.map (h a b))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih hj => exact .trans _ _ _ ih hj

theorem unit_link {x y : X.V} (u : X.E x y ⊕ X.E y x) : X.Linked y x := by
  cases u with
  | inl e => exact .symm _ _ (.rel _ _ ⟨e⟩)
  | inr e => exact .rel _ _ ⟨e⟩

variable (rtn : Return (X:=X) (Y:=Y) f)

theorem Return.reflect (rtn : Return (X:=X) (Y:=Y) f) {x y : X.V}
    (v : Y.Linked (f x) (f y)) : X.Linked x y :=
  .trans _ _ _ (.symm _ _ (unit_link (rtn.unit x)))
    (.trans _ _ _ (carry rtn.reverse v) (unit_link (rtn.unit y)))

variable (A : Setoid X.V) (B : Setoid Y.V)
  (hx : ∀ x y, A.r x y ↔ X.Linked x y)
  (hy : ∀ x y, B.r x y ↔ Y.Linked x y)

include rtn hx hy in
theorem induced :
    ∃ e : Quotient A ≃ Quotient B, ∀ x, e (Quotient.mk A x) = Quotient.mk B (f x) := by
  have u : ∀ {x y}, A.r x y → B.r (f x) (f y) :=
    fun {_ _} h => (hy _ _).mpr (carry rtn.forward ((hx _ _).mp h))
  have v : ∀ {x y}, B.r x y → A.r (rtn.back x) (rtn.back y) :=
    fun {_ _} h => (hx _ _).mpr (carry rtn.reverse ((hy _ _).mp h))
  let F : Quotient A → Quotient B := Quotient.map f (fun _ _ h => u h)
  let G : Quotient B → Quotient A := Quotient.map rtn.back (fun _ _ h => v h)
  have left : Function.LeftInverse G F := by
    intro w
    refine Quotient.inductionOn w ?_
    intro x
    apply Quotient.sound
    exact (hx _ _).mpr (unit_link (rtn.unit x))
  have right : Function.RightInverse G F := by
    intro w
    refine Quotient.inductionOn w ?_
    intro x
    apply Quotient.sound
    exact (hy _ _).mpr (unit_link (rtn.counit x))
  exact ⟨⟨F,G,left,right⟩,fun _ => rfl⟩

#print axioms carry
#print axioms Return.reflect
#print axioms induced
end Sketch
end


section
/-! Retain the actual compatible solutions and both vertices. -/


structure PolyEdge (u v : Left o W k) where
  gamma : Weight.compatiblePolys k I W 1
  xi : Weight.compatiblePolys k I W 0
  laws : ∀ m, Weight.Shell.At o
    ⟨u.val,((Weight.point_iff o u.val).mp u.property).1⟩
    ⟨v.val,((Weight.point_iff o v.val).mp v.property).1⟩ m (gamma.val m) (xi.val m)

abbrev Vert (P : Palette k I) (j : Side) (M : ℤ) := {x : Arrays P // MC P j M x}

structure ArrayEdge (u v : Vert P j M) where
  gamma : compatiblePolys P j M 1
  xi : compatiblePolys P j M 0
  laws : ∀ m, IntervalQuotient.At
    ⟨u.val,u.property.1⟩ ⟨v.val,v.property.1⟩ m (gamma.val m) (xi.val m)

def weighted (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) (W : ℕ) : Sketch :=
  ⟨Left o W k, PolyEdge⟩

def arrays (P : Palette k I) (j : Side) (M : ℤ) : Sketch :=
  ⟨Vert P j M, ArrayEdge⟩

theorem poly_edge (u v : Left o W k) :
    Nonempty (PolyEdge u v) ↔ Nonempty (Weight.Step o W u.val v.val) := by
  rw [Weight.Shell.family_iff]
  constructor
  · rintro ⟨x⟩
    exact ⟨((Weight.point_iff o _).mp u.property).1,((Weight.point_iff o _).mp v.property).1,
      x.gamma,x.xi,x.laws⟩
  rintro ⟨_,_,a,b,h⟩
  exact ⟨⟨a,b,h⟩⟩

theorem array_edge (u v : Vert P j M) :
    Nonempty (ArrayEdge u v) ↔ Edge P j M u.val v.val := by
  rw [IntervalQuotient.edge_iff]
  constructor
  · rintro ⟨x⟩
    exact ⟨u.property.1,v.property.1,x.gamma,x.xi,x.laws⟩
  rintro ⟨_,_,a,b,h⟩
  exact ⟨⟨a,b,h⟩⟩

theorem weighted_iff (x y : Left o W k) :
    (sourceEq o W k).r x y ↔ (weighted k o W).Linked x y := by
  have h : (fun a b : Left o W k => Nonempty (PolyEdge a b)) =
      (fun a b : Left o W k => Nonempty (Weight.Step o W a.val b.val)) :=
    funext fun a => funext fun b => propext (poly_edge a b)
  change Relation.EqvGen _ x y ↔ Relation.EqvGen (fun a b => Nonempty (PolyEdge a b)) x y
  rw [h]

theorem preserves {x y : Arrays P} (h : Relation.EqvGen (Edge P j M) x y) :
    MC P j M x ↔ MC P j M y := by
  induction h with
  | rel _ _ e => exact ⟨fun _ => e.2.1,fun _ => e.1⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

theorem rise {x y : Arrays P} (h : Relation.EqvGen (Edge P j M) x y)
    (hx : MC P j M x) (hy : MC P j M y) :
    (arrays P j M).Linked ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | rel _ _ e => exact .rel _ _ ((array_edge ⟨_,hx⟩ ⟨_,hy⟩).mpr e)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ (ih hy hx)
  | trans _ _ _ h _ ih hj =>
    have hm := (preserves h).mp hx
    exact .trans _ _ _ (ih hx hm) (hj hm hy)

theorem drop {x y : Vert P j M} (h : (arrays P j M).Linked x y) :
    Relation.EqvGen (Edge P j M) x.val y.val := by
  change Relation.EqvGen (fun a b : Vert P j M => Nonempty (ArrayEdge a b)) x y at h
  induction h with
  | rel x y e => exact .rel _ _ ((array_edge x y).mp e)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih hj => exact .trans _ _ _ ih hj

theorem arrays_iff (x y : Vert P j M) :
    Joined P j M x.val y.val ↔ (arrays P j M).Linked x y :=
  ⟨fun h => rise h.2.2 x.property y.property,fun h => ⟨x.property,y.property,drop h⟩⟩

theorem target_iff (x y : Right P W) :
    (targetEq P W).r x y ↔ (arrays P .even (W:ℤ)).Linked x y :=
  ⟨fun h => rise h x.property y.property,fun h => drop h⟩

#print axioms poly_edge
#print axioms array_edge
#print axioms weighted_iff
#print axioms arrays_iff
#print axioms target_iff
end


section
/-! Exact external boundary for Dolgushev–Rogers 2.2. Only its
0/1-simplices and the vertex restrictions of the two homotopies are
needed; no statement about paths, components or quotients is assumed.
Strict morphisms and Taylor morphisms use a single restricted theorem. -/


def straight (D : DRData P j l M R) (x : Vert P j M) : Vert P l M :=
  ⟨R x.val,map_MC P D x.property⟩

def push (T : Series P W) (hs : Swap T) (h : Core T o) (x : Left o W k) :
    Vert P .even (W:ℤ) :=
  ⟨T.star x.val,T.takes_direct ((dg_iff T o).mp ⟨hs,h⟩) x.property⟩

/-- Exactly the positive-tail objects already constructed. Each shifted
stage is a chain quasi-isomorphism. The linear arrow has literal degreewise
components on the indicated chains, not merely a quasi-isomorphic model. -/
inductive InstanceOf (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    (X Y : Sketch) → (X.V → Y.V) → Prop
  | linear (P : Palette k I) (j l : Side) (M : ℤ) (R : Module.End k (Arrays P))
      (D : DRData P j l M R)
      (every : ∀ r : ℤ, 1 ≤ r → Quasi (strict (D.linear r))) :
      InstanceOf k I (arrays P j M) (arrays P l M) (straight D)
  | taylor (P : Palette k I) (o : Weight.Labels I) (W : ℕ)
      (source : Weight.Filtered k o W) (target : FilteredLie P .even (W:ℤ))
      (T : Series P W) (hs : Swap T) (h : Core T o) (every : Every T) :
      InstanceOf k I (weighted k o W) (arrays P .even (W:ℤ)) (push T hs h)

/-- Thm 2.2, restricted to the one-dimensional data of each of the two
displayed actual presentations. The input is a genuine one-edge witness
at each vertex of either homotopy, not the desired component equivalence. -/
def SimplicialInput (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] : Prop :=
  ∀ {X Y : Sketch} {f : X.V → Y.V}, InstanceOf k I X Y f →
    Nonempty (Sketch.Return (X:=X) (Y:=Y) f)

theorem strict_input (dr : SimplicialInput k I) : DRComponentInput k I := by
  intro T a b N S D x y hx hy h
  obtain ⟨e⟩ := dr (InstanceOf.linear T a b N S D (fun r _ => strict_quasi (D.linear r)))
  let u : Vert T a N := ⟨x,hx⟩
  let v : Vert T a N := ⟨y,hy⟩
  exact (arrays_iff u v).mpr (e.reflect ((arrays_iff (straight D u) (straight D v)).mp h))

theorem taylor_input (dr : SimplicialInput k I) (P : Palette k I) (o : Weight.Labels I)
    (W : ℕ) : DR22 P o W := by
  intro s t T g qT
  obtain ⟨hs,h⟩ := (dg_iff T o).mpr g
  obtain ⟨e⟩ := dr (InstanceOf.taylor P o W s t T hs h (of_quasi T qT))
  obtain ⟨D,eq⟩ := Sketch.induced e (sourceEq o W k) (targetEq P W) weighted_iff target_iff
  exact ⟨D,fun x _ => eq x⟩

#print axioms straight
#print axioms push
#print axioms strict_input
#print axioms taylor_input
end


section
/-! Actual signed angular application, at the very same palette and labels. -/

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2800000

variable {A : Star.Analytic K k}

theorem selected_from_citation {J : Type} [Fintype J] [DecidableEq J]
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (s : Configuration.A5 A o P)
    (dr : SimplicialInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f : MvPowerSeries I k} {h : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hh : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual (normalized L h)))) :
    Polar.Contact f h :=
  selected_contact (A:=A) (P:=P) (o:=o) (W:=W) (f:=f) (h:=h) L ((seven_iff_A5 A o P).mpr s)
    (taylor_input dr P o W) (strict_input dr) large hf hh path

#print axioms selected_from_citation
end
end Shift.DR
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end

