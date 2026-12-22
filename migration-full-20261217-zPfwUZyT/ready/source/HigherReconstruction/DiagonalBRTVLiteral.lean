import HigherReconstruction.DiagonalBRTVRebase
import HigherReconstruction.DiagonalBRTVStandard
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

def chart (f : A) : (modelCat φ f).dg.RowsIso := by
  letI (s t : Shape) (n : ℤ) : Module k (s.entries t A n) := Module.compHom _ φ
  exact
    { X := fun q r n => q.down.size.entries r.down.size A n
      e := fun q r n =>
        LinearEquiv.ofBijective
          ({ toFun := equiv (castProbe q) (castProbe r) n
             map_add' := (equiv (castProbe q) (castProbe r) n).map_add
             map_smul' := fun a x => (equiv (castProbe q) (castProbe r) n).map_smul (φ a) x } :
            ((modelCat φ f).dg.hom q r).X n →ₗ[k] q.down.size.entries r.down.size A n)
          (equiv (castProbe q) (castProbe r) n).bijective }

/-- Ordinary finite parity matrices; the differential and composition
are identified below on their literal entries. -/
def literal (f : A) : Category.{u,v,v+1} k :=
  ⟨Label f,(chart φ f).rebase⟩

#print axioms chart
#print axioms literal
end Z2
end HigherReconstruction.PointRecovery.Morita
end
