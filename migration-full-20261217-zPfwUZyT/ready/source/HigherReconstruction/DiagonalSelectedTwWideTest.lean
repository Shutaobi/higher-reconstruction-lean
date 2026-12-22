import HigherReconstruction.DiagonalSelectedTwWideImage
import HigherReconstruction.DiagonalSelectedTwRightYoneda
import HigherReconstruction.DiagonalHolimInvariance

/-! Restricted Yoneda at one small object. We keep the actual
dg action on Hom_C(x,z). We never assume that the resulting
A-modules are homotopically projective. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
open Table (Test)
open Table (d₁)
universe w w'
variable {k : Type} [Field k] {O : Type w} {V : Type w'} {L : Table.{0,0,w} k O}
    {M : Table.{0,0,w'} k V} {X Y Z G : O} {p q n t a b : ℤ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7800


namespace Restriction
variable {A : Table.{0,0,0} k Unit} (F : A.Embedding L)

abbrev fx : O := F.obj ()
abbrev obj (x : O) : ModuleR (src A) := (Map.ofEmb F).restrict x

def send (x y : O) (n : ℤ) : (L.hom x y).X n →ₗ[k] (maps (obj F x) (obj F y)).X n where
  toFun u := ⟨fun i _ _ e => L.m (a:=F.obj i) e.down u,by
    intro i j q r s t m h e a b g z
    exact (L.reassoc e b h a u z ((F.arrow.f i j).app r g)).symm⟩
  map_add' u v := by
    apply graded_ext
    intro i q t e z
    exact LinearMap.congr_fun (map_add (L.m (a:=F.obj i) e) u v) z
  map_smul' c u := by
    apply graded_ext
    intro i q t e z
    exact LinearMap.congr_fun (map_smul (L.m (a:=F.obj i) e) c u) z

theorem send_at {x y : O} (u : (L.hom x y).X n) (i : Unit) (e : n+q=t)
    (z : (L.hom (F.obj i) x).X q) :
    (send F x y n u).val i q t ⟨e⟩ z = L.m e u z := rfl

def chain (x y : O) : Chain (L.hom x y) (maps (obj F x) (obj F y)) where
  app := send F x y
  comm n u := by
    apply graded_ext
    intro i q t e z
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    rw [maps_d _ i rfl,send_at,send_at,send_at]
    exact sub_eq_of_eq_add (L.leibniz rfl u z)

def dg : Map L (all (src A)) where
  obj := obj F
  f := chain F
  unit x := by
    apply graded_ext
    intro i q t e z
    obtain ⟨rfl⟩ : q=t := by omega
    exact (L.unit z).1
  prod e u v := by
    apply graded_ext
    intro i q t h z
    exact L.assoc e h u v z

/-- The original free module comparison, by the actual chosen
embedding into End(x), not merely an isomorphism on H⁰. -/
def regular : Natural (hom A ()) (obj F (fx F)) := (Map.ofEmb F).compare ()

theorem regular_quasi : (regular F).QuasiIso := fun i => F.arrow.quasi i ()

theorem regular_unit : ((regular F).atObj ()).app 0 (A.id ()) = L.id (fx F) :=
  F.arrow.one ()

#print axioms chain
#print axioms dg
#print axioms regular
#print axioms regular_quasi
#print axioms regular_unit
end Restriction
end HigherReconstruction.PointRecovery.Morita.DGRight
end

/-! The actual derived comparison out of a generated category,
tested against one fixed K-injective target rather than assuming
a dg enhancement of the restriction functor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
open Table (Test)
open Table (d₁)
universe w w'
variable {k : Type} [Field k] {O : Type w} {V : Type w'} {L : Table.{0,0,w} k O}
    {M : Table.{0,0,w'} k V} {X Y Z G : O} {p q n t a b : ℤ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7800


namespace Restriction
variable {A : Table.{0,0,0} k Unit} (F : A.Embedding L)
    {y : O} (J : Resolution (obj F y))

def compare : Natural
    ((Map.ofEmb (show L.Embedding L from ⟨id,Table.identity L⟩)).restrict y)
    ((dg F).restrict J.J) where
  atObj x := (Table.post (L:=all (src A)) (obj F x)
    ⟨closedMap J.unit,closed_d _⟩).comp (chain F x y)
  natural {X Y} n q t e g z := by
    change (all (src A)).m (zero_add t) (closedMap J.unit)
      (((dg F).f X y).app t (L.m e z g)) = (all (src A)).m e
        ((all (src A)).m (zero_add n) (closedMap J.unit) (((dg F).f Y y).app n z))
        (((dg F).f X Y).app q g)
    rw [(dg F).prod,(all (src A)).reassoc (zero_add n) e e (zero_add t)]
    rfl

theorem compare_at (x : O) (z : (L.hom x y).X n) :
    ((compare F J).atObj x).app n z =
      times (zero_add n) (closedMap J.unit) (send F x y n z) := rfl

theorem read_regular (x : (L.hom (fx F) y).X n) :
    read A () J.J n ((before (regular F) J.J).app n
      (((compare F J).atObj (fx F)).app n x)) =
      (J.unit.atObj ()).app n x := by
  change (((compare F J).atObj (fx F)).app n x).val () 0 n ⟨add_zero n⟩
    (((regular F).atObj ()).app 0 (A.id ())) = _
  rw [regular_unit,compare_at]
  refine (times_at (zero_add n) (closedMap J.unit) (send F (fx F) y n x)
    () (add_zero n) (add_zero n) (L.id (fx F))).trans ?_
  change (J.unit.atObj ()).app n (L.m (add_zero n) x (L.id (fx F))) = _
  exact congrArg (fun v : (L.hom (fx F) y).X n => (J.unit.atObj ()).app n v)
    (L.unit x).2

theorem at_base : Quasi ((compare F J).atObj (fx F)) := by
  have b := J.localizes _ _ (regular F) (regular_quasi F)
  have e : Quasi ((row A () J.J).comp (J.unit.atObj ())) :=
    (DiagonalTriangle.bij_quasi _ _ (row_bij A () J.J)).comp (J.iso ())
  apply b.cancel
  refine e.congr ?_
  intro n x
  change (row A () J.J).app n ((J.unit.atObj ()).app n x) =
    (before (regular F) J.J).app n (((compare F J).atObj (fx F)).app n x)
  rw [← read_regular F J,at_arrow]

theorem quasi (x : O) (gen : L.Hull (fx F) x) : Quasi ((compare F J).atObj x) :=
  quasi_of_acyclic _ (Wide.propagate (coneOf (compare F J)) (acyclic_cone _ (at_base F J)) gen)

#print axioms compare
#print axioms read_regular
#print axioms at_base
#print axioms quasi
end Restriction
end HigherReconstruction.PointRecovery.Morita.DGRight
end
