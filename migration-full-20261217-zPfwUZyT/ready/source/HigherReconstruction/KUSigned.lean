import HigherReconstruction.KUChain
import HigherReconstruction.DiagonalSelectedTwRealization

/-! The two retracts in the actual suspended matrix order.
In the slots (0,2),(2,0) (respectively (1,3),(3,1)) the first
matrix X←Y is a *signed projection* and the second Y←X is an inclusion.
We never regard the first one as an inclusion on these coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalClasses DiagonalEnriched DiagonalTower
universe u v w a b
variable {k : Type u} [Field k] {A : Type w} {B : Type a} {C : Type b} {N : ℕ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5300

/-- The raw dg-table dictionary, independent of the selected source
matrices. b₁ = -d; b₂ has the suspension sign of its *first* input.
Only the indicated coordinate projections and degree-zero parts enter. -/
structure RawCorner (Z : Rectifier k B C) (M : Category.{u,u,v} k) (X Y : M.Obj) where
  putP : (M.dg.hom Y X).X 0 →ₗ[k] Letters k C
  putI : (M.dg.hom X Y).X 0 →ₗ[k] Letters k C
  readP : Letters k C →ₗ[k] (M.dg.hom Y X).X 1
  readI : Letters k C →ₗ[k] (M.dg.hom X Y).X 1
  readE : Letters k C →ₗ[k] (M.dg.hom X X).X 0
  readH : Letters k C →ₗ[k] (M.dg.hom X X).X (-1)
  dP : ∀ p, readP (unary Z.target (putP p)) = -(M.dg.hom Y X).d 0 p
  dI : ∀ i, readI (unary Z.target (putI i)) = -(M.dg.hom X Y).d 0 i
  dE : ∀ v, readE (unary Z.target v) = -(M.dg.hom X X).d (-1) (readH v)
  mul : ∀ p i, readE (Rectifier.pair Z.target (putP p) (putI i)) =
    koszulSign k (-1) • M.dg.m (zero_add 0) p i

/-- Coordinates of the chosen twisted comparison. It is not assumed
that F₁ preserves binary products, even on cycles. No F₂ homotopy
or correction equation occurs among the hypotheses. -/
structure SignedRetract (Z : Rectifier k B C) (M : Category.{u,u,v} k) (X Y : M.Obj)
    (m : Ops k A) (δ ε x y h u : Mat k A N) where
  raw : RawCorner Z M X Y
  srcP : Mat k A N →ₗ[k] Letters k B
  srcI : Mat k A N →ₗ[k] Letters k B
  srcE : Mat k A N →ₗ[k] Letters k B
  dx : unary Z.source (srcP x) = srcP (diff m δ ε x)
  dy : unary Z.source (srcI y) = srcI (diff m ε δ y)
  dh : unary Z.source (srcE h) = srcE (diff m δ δ h)
  multiply : Rectifier.pair Z.source (srcP x) (srcI y) = srcE (comp m δ ε δ x y)
  sourceUnit : B
  targetUnit : C
  diagUnit : srcE u = Finsupp.single sourceUnit 1
  strict : Z.F [sourceUnit] = Finsupp.single targetUnit 1
  actualUnit : raw.readE (Finsupp.single targetUnit 1) = M.dg.id X
  P : (M.dg.hom Y X).X 0
  I : (M.dg.hom X Y).X 0
  Fp : unary Z.F (srcP x) = raw.putP P
  Fi : unary Z.F (srcI y) = raw.putI I

namespace SignedRetract
variable {M : Category.{u,u,v} k} {X Y : M.Obj} {m : Ops k A}
    {δ ε x y h u : Mat k A N} {Z : Rectifier k B C}
    (R : SignedRetract Z M X Y m δ ε x y h u)

/-- The degree -1 witness in the actual enhancement is F₂(x,y)−F₁(h).
In particular even when h=0 the F₂ term is not dropped. -/
def returnHomotopy : (M.dg.hom X X).X (-1) :=
  R.raw.readH (Rectifier.pair Z.F (R.srcP x) (R.srcI y)) -
    R.raw.readH (unary Z.F (R.srcE h))

theorem unit : R.raw.readE (unary Z.F (R.srcE u)) = M.dg.id X := by
  rw [R.diagUnit,unary_single,R.strict,R.actualUnit]

theorem closedP (cx : diff m δ ε x = 0) : (M.dg.hom Y X).d 0 (-R.P) = 0 := by
  have a := Z.one (R.srcP x)
  rw [R.dx,cx,map_zero,map_zero,R.Fp] at a
  rw [map_neg,← R.raw.dP,← a,map_zero]

theorem closedI (cy : diff m ε δ y = 0) : (M.dg.hom X Y).d 0 R.I = 0 := by
  have a := Z.one (R.srcI y)
  rw [R.dy,cy,map_zero,map_zero,R.Fi] at a
  have d := R.raw.dI R.I
  rw [← a,map_zero,eq_comm,neg_eq_zero] at d
  exact d

theorem return_balance {V : Type*} [AddCommGroup V] {p a b c : V}
    (e : -p + -a - c = -b) : a - b = -p - c := by
  calc
    a - b = a + (-p + -a - c) := by rw [e,sub_eq_add_neg]
    _ = -p - c := by abel

theorem corrected (cx : diff m δ ε x = 0) (cy : diff m ε δ y = 0)
    (law : diff m δ δ h = comp m δ ε δ x y - u) :
    (M.dg.hom X X).d (-1) R.returnHomotopy =
      M.dg.m (zero_add 0) (-R.P) R.I - M.dg.id X := by
  have t := Z.two (R.dx.trans (by rw [cx,map_zero])) (R.dy.trans (by rw [cy,map_zero]))
  rw [R.multiply,R.Fp,R.Fi] at t
  have r := congrArg R.raw.readE (Z.one (R.srcE h))
  rw [R.dh,law,map_sub,map_sub,map_sub,R.unit,t,map_add,R.raw.mul,
    show koszulSign k (-1) = -1 by simp [koszulSign],neg_one_smul,R.raw.dE,R.raw.dE] at r
  rw [returnHomotopy,map_sub,map_neg,LinearMap.neg_apply]
  exact return_balance (V:=(M.dg.hom X X).X 0) r

include R in
theorem split (cx : diff m δ ε x = 0) (cy : diff m ε δ y = 0)
    (law : diff m δ δ h = comp m δ ε δ x y - u) : M.dg.GrSplit X Y 0 := by
  let i : M.dg.ZMap X Y 0 := ⟨R.I,R.closedI cy⟩
  let p : M.dg.ZMap Y X 0 := ⟨-R.P,R.closedP cx⟩
  refine ⟨cls (M.dg.hom X Y) 0 i,cls (M.dg.hom Y X) 0 p,?_⟩
  refine (Table.comp_cls M.dg (zero_add (0:ℤ)) p i).trans ?_
  apply (cls_eq _ _).mpr
  apply (boundary_at (D:=M.dg.hom X X) (n:=(-1:ℤ)) _).mpr
  exact ⟨R.returnHomotopy,R.corrected cx cy law⟩

#print axioms RawCorner
#print axioms SignedRetract
#print axioms returnHomotopy
#print axioms unit
#print axioms closedP
#print axioms closedI
#print axioms return_balance
#print axioms corrected
#print axioms split
end SignedRetract

section
variable {M : Category.{u,u,v} k} {O : Type*} {H : Incidence A O}
    {e t : O} {L : Layout O N} {forgetShift : O → O} {g : A → ℤ}
    {V : Type*} {a : V → ℤ} {Z : Rectifier k B C}

/-- Two finite diagrams, read by the very same chosen rectification.
Both signatures use actual shifted copies, with no additional shift
correction on the matrix slots. -/
theorem ChosenGenerator.signed_hulls (R : ChosenGenerator k A V N H t)
    (v : R.Valid L forgetShift e g a) (ρ : O → M.Obj) (X₂ X₃ : M.Obj)
    (l₂ : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (l₃ : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
    (r₂ : SignedRetract Z M (ρ t) X₂ R.base (R.cells.twist 0) (R.cells.twist 2)
      R.cells.inT R.cells.outT R.cells.homT R.cells.t)
    (r₃ : SignedRetract Z M (ρ e) X₃ R.base (R.cells.twist 1) (R.cells.twist 3)
      R.cells.inE R.cells.outE R.cells.homE R.cells.e) :
    M.dg.Hull (ρ e) (ρ t) ∧ M.dg.Hull (ρ t) (ρ e) :=
  ⟨.summand (r₂.split v.thick.t_in v.thick.t_out v.thick.t_back) l₂.hull,
    .summand (r₃.split v.thick.e_in v.thick.e_out v.thick.e_back) l₃.hull⟩

#print axioms ChosenGenerator.signed_hulls
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
