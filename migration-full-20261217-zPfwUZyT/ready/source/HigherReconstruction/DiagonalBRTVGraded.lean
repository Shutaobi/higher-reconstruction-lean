import HigherReconstruction.DiagonalBRTVSlice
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


namespace Table
variable {L M : Table.{u,v,w} k S}

/-- A graded retraction, of arbitrary integral shift. -/
def GrSplit (L : Table.{u,v,w} k S) (x y : S) (n : ℤ) : Prop :=
  ∃ (a : L.Hom x y n) (b : L.Hom y x (-n)), L.comp (neg_add_cancel n) b a = L.ident x

theorem GrSplit.self (L : Table.{u,v,w} k S) (x : S) : L.GrSplit x x 0 :=
  ⟨L.ident x,L.ident x,(unitH (L.ident x)).1⟩

theorem GrSplit.zero (L : Table.{u,v,w} k S) (x y : S) : L.GrSplit x y 0 ↔ L.Split x y :=
  Iff.rfl

theorem Arrow.graded (F : L.Arrow M) (x y : S) (n : ℤ) :
    L.GrSplit x y n ↔ M.GrSplit x y n := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,(F.composition (neg_add_cancel n) b a).symm.trans
      ((congrArg _ h).trans (F.identity x))⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨a,rfl⟩ := (onH_bij _ (F.quasi x y) n).surjective a
    obtain ⟨b,rfl⟩ := (onH_bij _ (F.quasi y x) (-n)).surjective b
    refine ⟨a,b,(onH_bij _ (F.quasi x x) 0).injective ?_⟩
    rwa [F.composition,F.identity]

theorem Path.graded (h : L.Path M) (x y : S) (n : ℤ) :
    L.GrSplit x y n ↔ M.GrSplit x y n := by
  induction h with
  | right F => exact F.graded _ _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

end Table

theorem Route.graded {C D : Category.{u,v,w} k} (r : Route C D)
    {x y : C.Obj} {a b : D.Obj} (hx : r.carries x a) (hy : r.carries y b) (n : ℤ) :
    C.dg.GrSplit x y n ↔ D.dg.GrSplit a b n := by
  have t := r.restrict (fun i : Bool => if i then y else x)
    (fun i : Bool => if i then b else a) (by rintro (_|_); exact hx; exact hy)
  exact t.graded false true n

#print axioms Table.GrSplit.self
#print axioms Table.Arrow.graded
#print axioms Route.graded
end HigherReconstruction.PointRecovery.Morita
end
