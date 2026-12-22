import HigherReconstruction.DiagonalBRTVIdentity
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

theorem Match.combine (f : L.Match X Y) (g : L.Match Y Z) : Nonempty (L.Match X Z) :=
  Karoubi.unique (degreeZero f.f) (degreeZero f.g) (degreeZero g.g) (degreeZero g.f)
    f.gf g.fg (f.fg.trans g.gf.symm)

theorem Arrow.mapMatch (F : L.Arrow M) (f : L.Match X Y) : Nonempty (M.Match X Y) := by
  let g := onH (F.f X Y) 0 (degreeZero f.f)
  let h := onH (F.f Y X) 0 (degreeZero f.g)
  have e : M.Invertible g := by
    refine ⟨h,?_,?_⟩
    · exact (F.composition (zero_add 0) (degreeZero f.g) (degreeZero f.f)).symm.trans
        ((congrArg _ f.gf).trans (F.identity X))
    · exact (F.composition (zero_add 0) (degreeZero f.f) (degreeZero f.g)).symm.trans
        ((congrArg _ f.fg).trans (F.identity Y))
  exact e.matching

universe a
variable {J : Type a}

theorem ofFull {j : J → S} {x y : J} (m : (L.full j).Match x y) :
    Nonempty (L.Match (j x) (j y)) := ⟨⟨m.f,m.g,m.gf,m.fg⟩⟩

#print axioms Match.combine
#print axioms Arrow.mapMatch

end Table

theorem Route.replete {C D : Category.{u,v,w} k} (r : Route C D)
    {X X' : C.Obj} {Y Y' : D.Obj} (a : C.dg.Match X X') (b : D.dg.Match Y Y')
    (h : r.carries X Y) : r.carries X' Y' := by
  induction r with
  | forward F =>
    obtain ⟨m⟩ := F.arrow.mapMatch a
    obtain ⟨n⟩ := Table.ofFull m
    obtain ⟨t⟩ := n.rev.combine h.some
    exact t.combine b
  | symm _ ih => exact ih b a h
  | @trans C D E F G ih jh =>
    obtain ⟨Z,hx,hy⟩ := h
    exact ⟨Z,ih a (Table.Match.refl _ _) hx,jh (Table.Match.refl _ _) b hy⟩

#print axioms Route.replete
end HigherReconstruction.PointRecovery.Morita
end
