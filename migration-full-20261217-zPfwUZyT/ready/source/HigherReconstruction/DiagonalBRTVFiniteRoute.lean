import HigherReconstruction.DiagonalBRTVThickIff
import HigherReconstruction.DiagonalBRTVSlice
import HigherReconstruction.HHPeriodSupported
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

/-- Quasi-isomorphism of the actual chain maps preserves dimensions
in a fixed cohomological degree. -/
theorem Arrow.fin (F : L.Arrow M) (X Y : S) (n : ℤ) :
    FiniteDimensional k (L.Hom X Y n) ↔ FiniteDimensional k (M.Hom X Y n) := by
  let e := LinearEquiv.ofBijective _ (onH_bij _ (F.quasi X Y) n)
  constructor
  · intro h
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  · intro h
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem Path.fin (p : L.Path M) (X Y : S) (n : ℤ) :
    FiniteDimensional k (L.Hom X Y n) ↔ FiniteDimensional k (M.Hom X Y n) := by
  induction p with
  | right F => exact F.fin _ _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

#print axioms Path.fin
end Table

namespace Route

theorem fin {C D : Category.{u,v,w} k} (r : Route C D)
    {x : C.Obj} {y : D.Obj} (h : r.carries x y) (n : ℤ) :
    FiniteDimensional k (C.dg.Hom x x n) ↔ FiniteDimensional k (D.dg.Hom y y n) :=
  (r.restrict (fun _ : Unit => x) (fun _ : Unit => y) (fun _ => h)).fin () () n

open HigherReconstruction.Periodic (Cat)

theorem fin_obj (C : Cat.World.{u,w} k) (x : C.O) :
    C.G.FiniteEnd k x ↔ FiniteDimensional k (C.enhancement.dg.Hom x x 0) := by
  change FiniteDimensional k (C.G.space k x x 0) ↔ FiniteDimensional k (C.B.chain.table.Hom x x 0)
  let e := C.B.gradeClass x x 0
  constructor
  · intro h
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  · intro h
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem finite {C D : Cat.World.{u,w} k} (r : Route C.enhancement D.enhancement) :
    Nonempty (Route C.finite.enhancement D.finite.enhancement) :=
  Slice.restrict r (C.G.FiniteEnd k) (D.G.FiniteEnd k)
    (fun x y h => (fin_obj C x).trans ((r.fin h 0).trans (fin_obj D y).symm))

#print axioms fin
#print axioms finite
end Route
end HigherReconstruction.PointRecovery.Morita
end
