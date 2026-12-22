import HigherReconstruction.DiagonalBRTVCoordinates
import HigherReconstruction.DiagonalBRTVIso
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

variable {f : A} {X Y Z : Probe A (AddMonoidAlgebra.single 1 f)}

variable (φ : k →+* A)

def comparison (X Y : Probe A (AddMonoidAlgebra.single 1 f)) :
    Chain ((Slice.factors _ φ).dg.hom X Y)
      ((model φ (Factor.realize (f:=f))).hom (fold X) (fold Y)) where
  app n :=
    { toFun := replaceAr X Y n
      map_add' := (replaceAr X Y n).map_add
      map_smul' := fun a x => (replaceAr X Y n).map_smul (φ a) x }
  comm _ x := change_d x

abbrev Label (f : A) := ULift.{v+1} (Factor A f)

def castProbe (q : Label f) := q.down.realize

def includeFree (f : A) : (Slice.factors (AddMonoidAlgebra.single 1 f) φ).dg.Embedding
    (model φ (castProbe (f:=f))) where
  obj := fun X => ULift.up (fold X)
  arrow :=
    { f := comparison φ
      one := change_id
      mul := change_mul
      quasi := fun x y => ConeTransport.strictIso _ (fun n => (replaceAr x y n).bijective) }

def modelCat (f : A) : Category.{u,v,v+1} k :=
  ⟨Label f,model φ castProbe⟩

theorem dense (q : Label f) :
    ∃ x, (modelCat φ f).dg.Split q ((includeFree φ f).obj x) := by
  rcases q with ⟨q⟩
  refine ⟨q.realize,?_⟩
  change (modelCat φ f).dg.Split (ULift.up q) (ULift.up (fold q.realize))
  rw [q.left]
  exact Table.GrSplit.self _ _

#print axioms comparison
#print axioms includeFree
#print axioms dense

end Z2
end HigherReconstruction.PointRecovery.Morita
end
