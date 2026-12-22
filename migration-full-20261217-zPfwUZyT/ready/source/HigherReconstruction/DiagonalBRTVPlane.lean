import HigherReconstruction.DiagonalBRTVInflate
import HigherReconstruction.DiagonalBRTVVector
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

namespace Plane
variable (A : Type v) [CommRing A] (d : ℕ)

def frame := Shape.mk (Fin d) (fun _ => 0)
abbrev space := (frame d).blank A

theorem onto : Function.Surjective ((coord (space A d)).domRestrict ((space A d).obj.part 0)) := by
  intro v
  obtain ⟨x,h⟩ := Fold.surjective (space A d) 0 (fun j => v j.val)
  use x
  funext i
  let z : Fold.Row (space A d) 0 := ⟨i,show 2*((0+(0:ℤ))/2)=0+0 by decide⟩
  exact (coord_basis x z).trans (congrFun h z)

def ev : (space A d).obj.part 0 ≃ₗ[A] (Fin d → A) :=
  LinearEquiv.ofBijective ((coord (space A d)).domRestrict ((space A d).obj.part 0))
    ⟨coord_injective _ _,onto A d⟩

variable {A d} (q : Module.End A (Fin d → A))

def tab : Matrix (Fin d) (Fin d) A := LinearMap.toMatrix' q

def term : (shape (space A d)).entries (shape (space A d)) A 0 :=
  ⟨tab q,by
    intro i j hi
    exact (hi (show 2*((0+(0:ℤ)-0)/2)=0+0-0 by decide)).elim⟩

def lift : Ar (space A d) (space A d) 0 :=
  (equiv (space A d) (space A d) 0).symm (term q)

theorem lifted : matrix (lift q) = tab q :=
  congrArg Subtype.val ((equiv (space A d) (space A d) 0).apply_symm_apply (term q))

theorem eval (v : (space A d).space) :
    coord (space A d) ((lift q).val v) = q (coord (space A d) v) := by
  rw [action,lifted]
  exact LinearMap.toMatrix'_mulVec q _

theorem idem (h : q.comp q=q) : op (zero_add 0) (lift q) (lift q) = lift q := by
  apply injective
  rw [mul,lifted]
  change tab q * tab q = tab q
  apply Matrix.toLin'.injective
  have e : Matrix.toLin' (tab q) = q := LinearMap.ext (LinearMap.toMatrix'_mulVec q)
  rw [Matrix.toLin'_mul,e]
  exact h

#print axioms ev
#print axioms eval
#print axioms idem
end Plane

end Z2
end HigherReconstruction.PointRecovery.Morita
end
