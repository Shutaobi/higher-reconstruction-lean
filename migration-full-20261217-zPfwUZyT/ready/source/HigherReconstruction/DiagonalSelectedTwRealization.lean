import HigherReconstruction.DiagonalSelectedStrictUnits
import HigherReconstruction.DiagonalBRTVHull
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open PointRecovery.Morita DiagonalClasses DiagonalEnriched DiagonalTower
universe u v w
variable {k : Type u} [Field k] {A : Type w} {N : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

/-- The finite ordered twist filtered by its selected shifted cells.
Cone certificates are for the actual triangular extension (supplied by
the named Tw-to-dg comparison), not assertions of Hull membership.
The empty twist is a graded retract of the generator. -/
inductive OrderedCells (M : Category.{u,u,v} k) (gen : M.Obj) :
    List M.Obj → M.Obj → Prop
  | empty {z} (hz : M.dg.GrSplit z gen 0) : OrderedCells M gen [] z
  | cell {X Xminus Y Z : M.Obj} {l : List M.Obj} {n : ℤ}
      (tail : OrderedCells M gen l X) (shift : M.dg.GrSplit Y gen n)
      (tailShift : M.dg.GrSplit Xminus X (-1))
      (cone : M.dg.IsCone Xminus Y Z) : OrderedCells M gen (Y::l) Z

theorem OrderedCells.hull {M : Category.{u,u,v} k} {gen X : M.Obj}
    {l : List M.Obj} (p : OrderedCells M gen l X) : M.dg.Hull gen X := by
  induction p with
  | empty h => exact .summand h .base
  | cell _ hh sh c ih => exact .cone c (.summand sh ih) (.summand hh .base)

/-- Exact finite part of an A∞ realization that is used to recognize a
graded retract. The binary comparison holds up to an actual degree -1
witness, since a strict multiplicative map on chain representatives
need not exist for an A∞ realization. In particular this is not a
request to assume the resulting cohomology retraction or Hull. -/
structure RetractAt (M : Category.{u,u,v} k) (X Y : M.Obj)
    (m : Ops k A) (δ ε x y h u : Mat k A N) where
  i : Mat k A N →ₗ[k] (M.dg.hom X Y).X 0
  p : Mat k A N →ₗ[k] (M.dg.hom Y X).X 0
  i₁ : Mat k A N →ₗ[k] (M.dg.hom X Y).X 1
  p₁ : Mat k A N →ₗ[k] (M.dg.hom Y X).X 1
  e : Mat k A N →ₗ[k] (M.dg.hom X X).X 0
  h₁ : (M.dg.hom X X).X (-1)
  h₂ : (M.dg.hom X X).X (-1)
  d_i : (M.dg.hom X Y).d 0 (i x) = i₁ (diff m δ ε x)
  d_p : (M.dg.hom Y X).d 0 (p y) = p₁ (diff m ε δ y)
  d_h : (M.dg.hom X X).d (-1) h₁ = e (diff m δ δ h)
  unt : e u = M.dg.id X
  binary : (M.dg.hom X X).d (-1) h₂ =
    M.dg.m (zero_add 0) (p y) (i x) - e (comp m δ ε δ x y)

namespace RetractAt
variable {M : Category.{u,u,v} k} {X Y : M.Obj} {m : Ops k A}
    {δ ε x y h u : Mat k A N}
    (R : RetractAt M X Y m δ ε x y h u)

include R in
theorem split (ci : diff m δ ε x = 0) (cp : diff m ε δ y = 0)
    (law : diff m δ δ h = comp m δ ε δ x y - u) :
    M.dg.GrSplit X Y 0 := by
  let a : M.dg.ZMap X Y 0 := ⟨R.i x,by change (M.dg.hom X Y).d 0 (R.i x) = 0; rw [R.d_i,ci,map_zero]⟩
  let b : M.dg.ZMap Y X 0 := ⟨R.p y,by change (M.dg.hom Y X).d 0 (R.p y) = 0; rw [R.d_p,cp,map_zero]⟩
  refine ⟨cls (M.dg.hom X Y) 0 a,cls (M.dg.hom Y X) 0 b,?_⟩
  refine (Table.comp_cls M.dg (zero_add (0:ℤ)) b a).trans ?_
  apply (cls_eq _ _).mpr
  apply (boundary_at (D:=M.dg.hom X X) (n:=(-1:ℤ)) _).mpr
  refine ⟨R.h₂ + R.h₁,?_⟩
  change (M.dg.hom X X).d (-1) (R.h₂ + R.h₁) =
    M.dg.m (zero_add 0) (R.p y) (R.i x) - M.dg.id X
  rw [map_add,R.binary,R.d_h,law,map_sub,R.unt]
  abel

#print axioms split
end RetractAt

section
variable {M : Category.{u,u,v} k} {O : Type*} {H : Incidence A O}
    {e t : O} {L : Layout O N} {forgetShift : O → O} {g : A → ℤ}
    {B : Type*} {a : B → ℤ}

/-- Both generation directions on the same dg realization, with the
same four no-padding twists, marked objects and transported coefficients.
Only the local chart for each cone ladder and the finite Taylor
comparison at its marked retract are external. -/
theorem ChosenGenerator.reciprocal_hulls (R : ChosenGenerator k A B N H t)
    (V : R.Valid L forgetShift e g a) (ρ : O → M.Obj) (X₂ X₃ : M.Obj)
    (l₂ : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (l₃ : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
    (r₂ : RetractAt M (ρ t) X₂ R.base (R.cells.twist 0) (R.cells.twist 2)
      R.cells.inT R.cells.outT R.cells.homT R.cells.t)
    (r₃ : RetractAt M (ρ e) X₃ R.base (R.cells.twist 1) (R.cells.twist 3)
      R.cells.inE R.cells.outE R.cells.homE R.cells.e) :
    M.dg.Hull (ρ e) (ρ t) ∧ M.dg.Hull (ρ t) (ρ e) :=
  ⟨.summand (r₂.split V.thick.t_in V.thick.t_out V.thick.t_back) l₂.hull,.summand (r₃.split V.thick.e_in V.thick.e_out V.thick.e_back) l₃.hull⟩

#print axioms OrderedCells.hull
#print axioms ChosenGenerator.reciprocal_hulls
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
