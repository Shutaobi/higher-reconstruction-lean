import HigherReconstruction.DiagonalGraphJet
import HigherReconstruction.DiagonalEnhancementScalar
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


/-- Strictly central degree-zero family. All graded arrows, not only
cycles, are tested. Equivalently these are the Hochschild cocycles
supported solely on the empty words. -/
structure Strict (L : Table.{u,v,w} k S) where
  z : ∀ x, L.ZMap x x 0
  commute : ∀ {x y n} (f : (L.hom x y).X n),
    L.m (zero_add n) (z y).val f = L.m (add_zero n) f (z x).val

namespace Strict

def jet (z : L.Strict) : L.Jet where
  z := z.z
  h _ _ := 0
  dh x := by
    rw [LinearMap.zero_apply,map_zero]
    exact (sub_eq_zero.mpr (z.commute x.val)).symm

variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    (P : Probe A p → Prop)

def scalar (r : A) : (framed φ P).dg.Strict where
  z := Morita.scalarCycle φ P r
  commute {x y n} f := by
    let g : Ar x.val y.val n := f
    change op (zero_add n) (r • idP y.val) g = op (add_zero n) g (r • idP x.val)
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

theorem scalar_center (r : A) :
    (scalar φ P r).jet.center = Morita.scalar φ P r := by
  apply Center.ext
  intro x
  rfl

#print axioms jet
#print axioms scalar
#print axioms scalar_center
end Strict
end Table
end HigherReconstruction.PointRecovery.Morita
end
