import HigherReconstruction.KSHull

/-! A single-object realization does not require a prior proof that its
image is the marked hull. A quasi-fully-faithful dg roof to that hull
containing its named generator is enough. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S J : Type w} {L : Table.{u,v,w} k S}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 140000

theorem Hull.to_family {a b : S} {g : J → S}
    (h : L.Hull a b) (j : J) (m : L.Match (g j) a) : L.Span g b := by
  induction h with
  | base => exact .summand (n:=0) ⟨degreeZero m.g,degreeZero m.f,m.fg⟩ (.base j)
  | summand e _ ih => exact .summand e ih
  | cone e _ _ ih jh => exact .cone e ih jh

#print axioms Hull.to_family
end HigherReconstruction.PointRecovery.Morita.Table
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet
universe u w w'
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 170000
variable {k : Type u} [Field k] {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {S : Singularity k R} {S' : Singularity k R'}
    {M : Category.{u,u,u+1} k} {e t : M.Obj}

/-- The embedding is only quasi-fully faithful. Its target is generated
by one named object on the nose, which is in its image up to H⁰. -/
structure PointedRoof (S : Singularity k R) (M : Category.{u,u,u+1} k) (e : M.Obj) where
  apex : Category.{u,u,u+1} k
  y : apex.Obj
  left : Route apex S.supported
  right : apex.dg.Embedding (M.hull e).dg
  first : left.carries y S.marked
  second : Nonempty ((M.hull e).dg.Match (right.obj y) ⟨e,.base⟩)

#print axioms PointedRoof
namespace PointedRoof
variable (F : PointedRoof S M e)

theorem spans (x : (M.hull e).Obj) :
    (M.hull e).dg.Span F.right.obj x := by
  have hx : (M.hull e).dg.Hull ⟨e,.base⟩ x := Table.Hull.generator (L:=M.dg) e x
  exact hx.to_family F.y F.second.some

def upgrade (F : PointedRoof S M e)
    (hc : M.dg.Pretriangulated)
    (hs : S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg) :
    QuasiEquivalence F.apex (M.hull e) := by
  have hu := F.left.pre.mpr hs.1
  have hv := F.left.karoubi.mpr hs.2
  have hm : (M.hull e).dg.Pretriangulated := Table.Hull.pre (L:=M.dg) e hc
  exact ⟨F.right,F.right.dense hu.2 hm.2 F.spans hu.1 hv⟩

def realizes (F : PointedRoof S M e)
    (hc : M.dg.Pretriangulated)
    (hs : S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg) :
    Realizes S M e where
  route := F.left.symm.trans (.forward (F.upgrade hc hs))
  mark := ⟨F.y,F.first,F.second⟩

variable [CharZero k] {I I' : Type u} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  {A : Split k I J} {B : Split k I' J'}
  {a : R ≃ₐ[k] Hyp A.potential} {a' : R' ≃ₐ[k] Hyp B.potential}

/-- Both actual marked roofs, one ambient category, and witnesses in
both directions. Essential surjectivity is derived independently of the
mutual generation step. -/
def pair (F : PointedRoof S M e) (G : PointedRoof S' M t) (hc : M.dg.Pretriangulated)
    (et : M.dg.Hull e t) (te : M.dg.Hull t e)
    (U : Comparison A a S) (V : Comparison B a' S')
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0) : CommonHull S S' :=
  ⟨M,e,t,F.realizes hc (U.eligible nz),G.realizes hc (V.eligible nz'),et,te⟩

#print axioms spans
#print axioms upgrade
#print axioms realizes
#print axioms pair
end PointedRoof
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
