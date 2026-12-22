import HigherReconstruction.DiagonalBRTVAdmit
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

variable {M : Table.{u,v,w} k S}

/-- A graded isomorphism of degree n, not merely a retraction.
It represents an n-shift of X. -/
def Shift (L : Table.{u,v,w} k S) (Y X : S) (n : ℤ) : Prop :=
  ∃ (a : L.Hom Y X n) (b : L.Hom X Y (-n)),
    L.comp (neg_add_cancel n) b a = L.ident Y ∧ L.comp (add_neg_cancel n) a b = L.ident X

def Shifts (L : Table.{u,v,w} k S) : Prop := ∀ X n, ∃ Y, L.Shift Y X n

theorem Arrow.shift (F : L.Arrow M) (X Y : S) (n : ℤ) :
    L.Shift Y X n ↔ M.Shift Y X n := by
  constructor
  · rintro ⟨a,b,h,g⟩
    exact ⟨_,_,(F.composition (neg_add_cancel n) b a).symm.trans
      ((congrArg _ h).trans (F.identity Y)),(F.composition (add_neg_cancel n) a b).symm.trans
      ((congrArg _ g).trans (F.identity X))⟩
  · rintro ⟨a,b,h,g⟩
    obtain ⟨a,rfl⟩ := (onH_bij _ (F.quasi Y X) n).surjective a
    obtain ⟨b,rfl⟩ := (onH_bij _ (F.quasi X Y) (-n)).surjective b
    refine ⟨a,b,(onH_bij _ (F.quasi Y Y) 0).injective ?_,
      (onH_bij _ (F.quasi X X) 0).injective ?_⟩
    · rwa [F.composition,F.identity]
    · rwa [F.composition,F.identity]

theorem Arrow.shifts (F : L.Arrow M) : L.Shifts ↔ M.Shifts := by
  unfold Shifts
  exact forall_congr' fun X => forall_congr' fun n => exists_congr fun Y => F.shift X Y n

/-- Every integral shift and the represented Yoneda cone of every
specified closed degree-zero arrow exist in the table. -/
def Pretriangulated (L : Table.{u,v,w} k S) : Prop := L.Shifts ∧ L.Cones

theorem Path.pre (h : L.Path M) : L.Pretriangulated ↔ M.Pretriangulated := by
  induction h with
  | right F => exact and_congr F.shifts F.cones
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

#print axioms Arrow.shift
#print axioms Path.pre
end Table
end HigherReconstruction.PointRecovery.Morita
end
