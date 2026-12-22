import HigherReconstruction.PeifferNodePointResult
import HigherReconstruction.HHBarCharHExtPolarInput

/-! # The original split target potential itself has zero residual

The input has no Koszul columns, rank profile, match, contact, or chosen shape.
The same h that occurs in the input equation is annihilated by the conclusion. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalSeriesPartial
open Characteristic.K Characteristic.K.Axis.Residual
open HExt.Polar
universe u
variable {k I J S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing S] [Algebra k S]
  (A : Data k I J) (dim : Fintype.card I = 4) (a : S ≃ₐ[k] TargetRing A.potential)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4300

def polarTarget (d : Fintype.card I = 4) (b : S ≃ₐ[k] TargetRing A.potential) :
    Target k S where
  I := I
  dim := d
  T := A.T
  b := A.cols
  C := A.chart
  J := J
  y := A.y
  z := A.w
  o := A.o
  B := A.blocks
  normal := A.normal
  layout := A.layout
  present := b

theorem erased_column {i j : I} (h : A.cols i = X j) :
    Small.shrinkP k (Characteristic.K.Axis.Residual.axes A.y A.w A.o) (X j) = 0 := by
  apply shrink_x
  by_contra miss
  rw [mem_axes] at miss
  have e := A.shape.rest j
    (fun ⟨l,t⟩ => miss (.inr (.inl ⟨l,t.symm⟩))) (fun t => miss (.inr (.inr t))) i
  rw [h,bump,coeff_X,if_pos rfl] at e
  exact one_ne_zero e

theorem polar_zero (p : (polarTarget A dim a).Recovered) : A.h = 0 := by
  obtain ⟨⟨m,_,_,e⟩,_⟩ := p
  let g : Marking A.cols := m
  have eq : splitF A.y A.w A.o A.h =
      X (g.e (y k)) * X (g.e (z k)) + X (g.e (sq k)) * X (g.e (sq k)) := e
  rw [←shrinkF A.h,eq,map_add,map_mul,map_mul,erased_column A g.left,
    erased_column A g.square,mul_zero,mul_zero,zero_add]

open Periodic (Cat)
open IsLocalRing
variable {G : Type u} [IsLocalRing S] [IsNoetherianRing S] [AddCommGroup G]
  [Module k G] [Module S G] [IsScalarTower k S G] [Module.Finite S G]
  (c : FiniteQuotient.Corner S G) (θ : c.A k ≃ₐ[k] O k)
  (res : Function.Surjective (algebraMap k (S ⧸ maximalIdeal S)))
  (mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast S G 3)

include dim a θ res mcm in
theorem polar_recovery (roots : HHPrimitive.Block.RootCondition k)
    (U V : Cat.World.{u,u+1} k) (i : U.O) (j : V.O)
    (p : supportedPath U V i j) (m : Probes A.chart U V i j p) :
    A.h = 0 ∧ Nonempty (Surface k ≃ₐ[k] S) := by
  have h := (polarTarget A dim a).recover c θ res mcm roots U V i j p m
  exact ⟨polar_zero A dim a h,h.2⟩

#print axioms polarTarget
#print axioms erased_column
#print axioms polar_zero
#print axioms polar_recovery
end HigherReconstruction.ResidueDual.Node.Chart

