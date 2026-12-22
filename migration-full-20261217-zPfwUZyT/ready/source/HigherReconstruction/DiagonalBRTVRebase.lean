import HigherReconstruction.DiagonalBRTVRowsIso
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
variable {L : Table.{u,v,w} k S}

namespace RowsIso
variable (C : L.RowsIso)

/-- Express a dg table entirely in the chosen coordinates. -/
def rebase : Table.{u,v,w} k S where
  hom := C.hom
  id a := C.e a a 0 (L.id a)
  m := C.mul
  closed a := by rw [C.on_d,L.closed,map_zero]
  unit {a b p} x := by
    obtain ⟨u,rfl⟩ := (C.e a b p).surjective x
    erw [C.on_mul,C.on_mul,(L.unit u).1,(L.unit u).2]
    exact ⟨rfl,rfl⟩
  assoc {a b c d p q r n t} e h x y z := by
    obtain ⟨u,rfl⟩ := (C.e c d p).surjective x
    obtain ⟨v,rfl⟩ := (C.e b c q).surjective y
    obtain ⟨w,rfl⟩ := (C.e a b r).surjective z
    erw [C.on_mul e u v,C.on_mul rfl v w,C.on_mul,C.on_mul,L.assoc e h]
  leibniz {a b c p q n} e x y := by
    obtain ⟨u,rfl⟩ := (C.e b c p).surjective x
    obtain ⟨v,rfl⟩ := (C.e a b q).surjective y
    erw [C.on_mul,C.on_d,C.on_d,C.on_d,C.on_mul,C.on_mul,L.leibniz,map_add]
    unfold twist
    split
    · rfl
    · rw [map_neg]

def forward : L.Arrow C.rebase where
  f a b :=
    { app := fun n => (C.e a b n).toLinearMap
      comm := fun _ x => C.on_d x }
  one _ := rfl
  mul e x y := (C.on_mul e x y).symm
  quasi := fun a b => ConeTransport.strictIso _ (fun n => (C.e a b n).bijective)

#print axioms rebase
#print axioms forward
end RowsIso
end Table
end HigherReconstruction.PointRecovery.Morita
end
