import HigherReconstruction.KPPair

/-! Common enhanced realization of the two transported marked algebras.
The named single-generator realization is used separately at E and T;
neither compares the two input categories. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] {C : Category.{u,v,w} k} {e t : C.Obj}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 120000

theorem Table.Hull.flatten {S : Type w} {L : Table.{u,v,w} k S} {x y z : S}
    (xy : L.Hull x y) (yz : L.Hull y z) : L.Hull x z := by
  induction yz with
  | base => exact xy
  | summand e _ ih => exact .summand e ih
  | cone h _ _ ih jh => exact .cone h ih jh

/-- The *same* full subcategory: the comparison leaves each label's
underlying object and every dg Hom unchanged. -/
def exchange (et : C.dg.Hull e t) (te : C.dg.Hull t e) :
    QuasiEquivalence (C.hull e) (C.hull t) where
  obj x := ⟨x.val,te.flatten x.property⟩
  arrow := Table.identity (C.hull e).dg
  dense y := ⟨⟨y.val,et.flatten y.property⟩,⟨Table.Match.refl _ y⟩⟩

/-- An already pretriangulated, Karoubi-complete category represents
its perfect completion itself. Closure of cones (not arbitrary formal
triangles) is the field needed to build the precise PerfModel. -/
def intrinsicPerf (C : Category.{u,v,w} k)
    (h : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg) : PerfModel C where
  model := C
  yoneda := ⟨id,Table.identity C.dg⟩
  cones := h.1.2
  generates x := .base x

#print axioms Table.Hull.flatten
#print axioms exchange
#print axioms intrinsicPerf
end HigherReconstruction.PointRecovery.Morita
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet
universe u w w'
set_option maxHeartbeats 1700000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 150000
variable {k : Type u} [Field k] {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {S : Singularity k R} {S' : Singularity k R'}

/-- Exact single-object realization at the specified marked generator x.
This is the one-generator Keller input, not an equivalence to all M. -/
structure Realizes (S : Singularity k R) (M : Category.{u,u,u+1} k) (x : M.Obj) where
  route : Route S.supported (M.hull x)
  mark : route.carries S.marked ⟨x,Table.Hull.base⟩

structure CommonHull (S : Singularity k R) (S' : Singularity k R') where
  M : Category.{u,u,u+1} k
  e : M.Obj
  t : M.Obj
  left : Realizes S M e
  right : Realizes S' M t
  byE : M.dg.Hull e t
  byT : M.dg.Hull t e

namespace CommonHull
variable (H : CommonHull S S')

def through : Route S.supported S'.supported :=
  (H.left.route.trans (.forward (exchange (C:=H.M) H.byE H.byT))).trans H.right.route.symm

theorem keeps_right :
    ∃ T : S.supported.Obj,
      H.left.route.carries T ⟨H.t,H.byE⟩ ∧ H.through.carries T S'.marked := by
  obtain ⟨x,hx⟩ := H.left.route.total.2 ⟨H.t,H.byE⟩
  exact ⟨x,hx,_,⟨_,hx,⟨Table.Match.refl _ _⟩⟩,H.right.mark⟩

theorem keeps_left :
    ∃ E : S'.supported.Obj,
      H.right.route.carries E ⟨H.e,H.byT⟩ ∧ H.through.carries S.marked E := by
  obtain ⟨y,hy⟩ := H.right.route.total.2 ⟨H.e,H.byT⟩
  exact ⟨y,hy,_,⟨_,H.left.mark,⟨Table.Match.refl _ _⟩⟩,hy⟩

variable [CharZero k] {I I' : Type u} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  {A : Split k I J} {B : Split k I' J'}
  {a : R ≃ₐ[k] Hyp A.potential} {a' : R' ≃ₐ[k] Hyp B.potential}
  (U : Comparison A a S) (V : Comparison B a' S')
  (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)

/-- For the exact two BRTV/PV presentations at the computed full
equations. Pretriangulated and Karoubi-complete from the given comparisons. -/
def onPerfect (H : CommonHull S S') (U : Comparison A a S) (V : Comparison B a' S')
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0) : OnPerfect S.supported S'.supported :=
  ⟨intrinsicPerf _ (U.eligible nz),intrinsicPerf _ (V.eligible nz'),H.through⟩

theorem matched_image :
    ∃ T : S.supported.Obj, H.left.route.carries T ⟨H.t,H.byE⟩ ∧
      ((H.onPerfect U V nz nz').descend (U.eligible nz) (V.eligible nz')).carries T S'.marked := by
  obtain ⟨x,hx,hy⟩ := H.keeps_right
  exact ⟨x,hx,(H.onPerfect U V nz nz').carries (U.eligible nz) (V.eligible nz') hy⟩

#print axioms through
#print axioms keeps_right
#print axioms keeps_left
#print axioms onPerfect
#print axioms matched_image
end CommonHull
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
