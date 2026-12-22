import HigherReconstruction.DiagonalWalkActualHRestriction31

/-! The actual zero-arity family of identity arrows supplies the unit,
and the genuine restriction preserves that class literally. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower DiagonalClasses
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (A : L.Embedding M)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 130000

def actualWalkStrictId31 (L : Table.{u,max u v,w} k S) : L.Strict where
  z a := ⟨L.id a,L.closed a⟩
  commute f := (L.unit f).1.trans (L.unit f).2.symm

def actualWalkUnitCycle31 (L : Table.{u,max u v,w} k S) : Cycle L 0 :=
  Cycle.fromCenter (actualWalkStrictId31 L)

def actualWalkUnit31 (L : Table.{u,max u v,w} k S) : H (actualWalkHochschild31 L) 0 :=
  actualWalkClass31 (actualWalkUnitCycle31 L)

theorem actualWalkUnit31_fits :
    Fits A (actualWalkUnitCycle31 L).terms (actualWalkUnitCycle31 M).terms := by
  intro x y n a h
  cases a with
  | nil =>
      have e : (0:ℤ)=n := h
      cases e
      exact A.arrow.one x
  | cons b a =>
      have hB : (Walk.cons (A.push _ _ _ b) (a.map A)).deg+0=n := by
        change ((Walk.cons b a).map A).deg+0=n
        rw [deg_map]
        exact h
      change A.push _ _ n (constant (actualWalkStrictId31 L) (.cons b a) h) =
        constant (actualWalkStrictId31 M) (.cons (A.push _ _ _ b) (a.map A)) hB
      rw [constant_cons,map_zero,constant_cons]

theorem actualWalkUnitCycle31_restrict (q : Total A) :
    Cycle.restrict q (actualWalkUnitCycle31 M) = actualWalkUnitCycle31 L := by
  have e : @(Cycle.restrict q (actualWalkUnitCycle31 M)).terms = @(actualWalkUnitCycle31 L).terms := by
    funext x y n a h
    apply (q x y n).injective
    exact (Cycle.restrict_eq q (actualWalkUnitCycle31 M) a h).trans (actualWalkUnit31_fits A a h).symm
  have eq_cycle {x y : Walk.Cycle L 0} (h : @x.terms = @y.terms) : x=y := by
    cases x
    cases y
    congr
  exact eq_cycle e

theorem actualWalkUnit31_restrict (q : Total A) :
    actualWalkPullH31 q 0 (actualWalkUnit31 M) = actualWalkUnit31 L :=
  (actualWalkPullH31_literal q (actualWalkUnitCycle31 M)).trans
    (congrArg actualWalkClass31 (actualWalkUnitCycle31_restrict A q))

#print axioms actualWalkUnit31_fits
#print axioms actualWalkUnitCycle31_restrict
#print axioms actualWalkUnit31_restrict
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
