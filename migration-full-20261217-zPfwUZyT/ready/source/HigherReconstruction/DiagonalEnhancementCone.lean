import HigherReconstruction.DiagonalEnhancementFull
import HigherReconstruction.DiagonalEnhancementLeibniz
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

namespace Stitch
variable {X Y : J → S} {a b c d : J}
variable (m : ∀ a, L.Match (X a) (Y a))

/-- The dg table of upper triangular arrows between the cones of a family
of homotopy equivalences, even for unbounded Hom complexes. -/
def bridge : Table.{u,v,b} k J where
  hom := hom m
  id := one L X Y
  m := prod
  closed := closed m
  unit := unital
  assoc := assoc
  leibniz := rule m

def left : (bridge m).Arrow (L.full X) where
  f a b := Bridge.fst (post (X a) (m b).f) (pre (Y b) (m a).f)
  one _ := rfl
  mul _ _ _ := rfl
  quasi a b := (Bridge.cover_fst _ _ ((m a).pre_quasi (Y b))).quasi

def right : (bridge m).Arrow (L.full Y) where
  f a b := Bridge.snd (post (X a) (m b).f) (pre (Y b) (m a).f)
  one _ := rfl
  mul _ _ _ := rfl
  quasi a b := (Bridge.cover_snd _ _ ((m b).post_quasi (X a))).quasi

include m in
theorem path : (L.full X).Path (L.full Y) :=
  (Path.right (left m)).symm.trans (.right (right m))

#print axioms bridge
#print axioms path
end Stitch
end Table
end HigherReconstruction.PointRecovery.Morita
end
