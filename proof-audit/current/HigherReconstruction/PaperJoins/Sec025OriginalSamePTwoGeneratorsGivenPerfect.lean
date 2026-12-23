import HigherReconstruction.KPPair
import HigherReconstruction.DiagonalBRTVReplete

/-! Proposition 2.5: the two *untwisted* objects used for Keller's restrictions
inside the target perfect enhancement of the given Morita path.
The selected object T is supplied by the original AtRegular; no new representative
or additional generation, density or HH hypothesis is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type u} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type v} {J' : Type w} [Fintype J] [Fintype J']
  {R R' : Type u} [CommRing R] [CommRing R']
  [Algebra k R] [Algebra k R'] [IsLocalRing R] [IsLocalRing R']

omit [CharZero k] in
private theorem actualYonedaHull25 {C : Category.{u,v,w} k} (P : PerfModel C)
    (hc : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg) (x : C.Obj)
    (gen : ∀ y, C.dg.Hull x y) (Z : P.model.Obj) :
    P.model.dg.Hull (P.yoneda.obj x) Z := by
  let r : Route C P.model := .forward (P.collapse hc.1 hc.2)
  have h : r.carries x (P.yoneda.obj x) := ⟨Table.Match.refl _ _⟩
  obtain ⟨y,hy⟩ := r.total.2 Z
  exact r.into_hull h hy (gen y)

theorem originalSelectedTwoGeneratorsInGivenPerfect25
    {D : Split k I J} {E : Split k I' J'} {S : Singularity k R} {S' : Singularity k R'}
    {e : R ≃ₐ[k] Hyp D.potential} {e' : R' ≃ₐ[k] Hyp E.potential}
    (U : Singularity.Comparison D e S) (V : Singularity.Comparison E e' S')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (p : OnPerfect S.supported S'.supported) {T : S'.supported.Obj}
    (a : Singularity.AtRegular (S:=S') (S':=S) (p.descend (U.eligible nz) (V.eligible nz'))
      E.normalized.cols D.normalized.cols T) :
    p.equiv.carries (p.left.yoneda.obj S.marked) (p.right.yoneda.obj T) ∧
    (∀ Z, p.right.model.dg.Hull (p.right.yoneda.obj T) Z) ∧
    (∀ Z, p.right.model.dg.Hull (p.right.yoneda.obj S'.marked) Z) := by
  have desc : ∃ v, (∃ u, Nonempty (p.left.model.dg.Match (p.left.yoneda.obj S.marked) u) ∧
      p.equiv.carries u v) ∧ Nonempty (p.right.model.dg.Match (p.right.yoneda.obj T) v) :=
    a.image.marked
  obtain ⟨v,⟨u,⟨hu⟩,huv⟩,⟨hv⟩⟩ := desc
  have same := p.equiv.replete hu.rev hv.rev huv
  refine ⟨same,?_,actualYonedaHull25 p.right (V.eligible nz') S'.marked S'.generates⟩
  intro Z
  obtain ⟨X,hX⟩ := p.equiv.total.2 Z
  exact p.equiv.into_hull same hX
    (actualYonedaHull25 p.left (U.eligible nz) S.marked S.generates X)

#print axioms originalSelectedTwoGeneratorsInGivenPerfect25
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
end
