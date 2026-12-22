import HigherReconstruction.DiagonalSelectedTwActualRoute
import HigherReconstruction.DiagonalSelectedTwAssembled
import HigherReconstruction.DiagonalFieldResolution
import HigherReconstruction.DiagonalBRTVIdentity
/-! At a single strict quasi-isomorphism, use the literally free module
on its target twice, once with scalars restricted along that arrow.
Resolution choices are raw cobar resolutions. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalTower DiagonalWeights DiagonalRight DiagonalEnriched HHPrimitive
open Restriction
variable {k : Type} [Field k] (A : DiagonalDGA.Algebra.{0,0} k)
    {C : Category.{0,0,1} k}
set_option maxHeartbeats 1950000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 190000

def fixed : Resolution (hom (Table.single A) ()) :=
  DiagonalDGA.fieldResolution A _

def perfect := standard (fixed A)

def free : (perfect A).Obj := generator (fixed A)

theorem at_algebra (F : (Table.single A).Embedding C.dg)
    (gen : ∀ z, C.dg.Hull (F.obj ()) z)
    (ok : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg) :
    ∃ r : Route C (perfect A), r.carries (F.obj ()) (free A) :=
  Restriction.route F (fun _ => DiagonalDGA.fieldResolution A _) (fixed A) ok.1 ok.2 gen

def literal := (category A.source).hull (hom (Table.single A) ())

def baseModule : (literal A).Obj := ⟨hom (Table.single A) (),.base⟩

def enter : (Table.single A).Embedding (literal A).dg :=
  ⟨fun _ => baseModule A,(yoneda (Table.single A)).arrow⟩

theorem literal_ok : (literal A).dg.Pretriangulated ∧ Table.Karoubi.closed (literal A).dg :=
  ⟨Table.Hull.pre (L:=all A.source) _ (pre _),Table.Hull.closed (complete A.source) _⟩

variable {A} {B : DiagonalDGA.Algebra.{0,0} k}

theorem step (f : (Table.single A).Arrow (Table.single B)) :
    ∃ r : Route (perfect A) (perfect B), r.carries (free A) (free B) := by
  let q : (Table.single A).Embedding (Table.single B) := ⟨id,f⟩
  have spans : ∀ z, (literal B).dg.Hull (baseModule B) z :=
    Table.Hull.generator (L:=all B.source) (hom (Table.single B) ())
  obtain ⟨s,hs⟩ := at_algebra A (C:=literal B) (q.combine (enter B)) spans (literal_ok B)
  obtain ⟨t,ht⟩ := at_algebra B (C:=literal B) (enter B) spans (literal_ok B)
  exact ⟨s.symm.trans t,baseModule B,hs,ht⟩

theorem along {P Q : COS.AlgebraDG k} (p : COS.Zigzag P Q) :
    ∃ r : Route (perfect (indexed P)) (perfect (indexed Q)),
      r.carries (free (indexed P)) (free (indexed Q)) := by
  induction p with
  | nil => exact ⟨Route.identityLeg _,⟨Table.Match.refl _ _⟩⟩
  | @fwd B D _ f ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := step (piece_arrow f)
    exact ⟨r.trans s,free (indexed B),hr,hs⟩
  | @bwd B D _ f ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := step (piece_arrow f)
    exact ⟨r.trans s.symm,free (indexed B),hr,hs⟩

#print axioms fixed
#print axioms at_algebra
#print axioms enter
#print axioms literal_ok
#print axioms step
#print axioms along
end HigherReconstruction.PointRecovery.Morita.DGRight
end
