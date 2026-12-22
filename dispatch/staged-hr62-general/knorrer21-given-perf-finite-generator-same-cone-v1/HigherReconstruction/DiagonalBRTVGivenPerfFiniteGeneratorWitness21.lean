import HigherReconstruction.DiagonalBRTVInternalHullAmbientSameCone21
import HigherReconstruction.DiagonalBRTVPerfModel
import HigherReconstruction.DiagonalBRTVEligible
import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31

/-! Carry the actual left residue generator through the given enhanced
Perf comparison. The output records its genuine right Yoneda label
and finite graded-retract/representable-cone witnesses in both
directions with the original right residue generator. In particular
nothing assumes that the residue objects themselves are matched. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.OnPerfect
universe u v w
variable {k : Type u} [Field k] {C D : Category.{u,v,w} k}
  {K : C.Obj} {T : D.Obj}

theorem carries_finite_generator21 (p : OnPerfect (C.hull K) (D.hull T))
    (hc : (C.hull K).dg.Pretriangulated ∧ Table.Karoubi.closed (C.hull K).dg)
    (hd : (D.hull T).dg.Pretriangulated ∧ Table.Karoubi.closed (D.hull T).dg)
    (hcone : D.dg.Cones) :
    ∃ Y : (D.hull T).Obj,
      p.equiv.carries (p.left.yoneda.obj (⟨K,Table.Hull.base⟩ : (C.hull K).Obj))
        (p.right.yoneda.obj Y) ∧
      D.dg.Hull T Y.val ∧ D.dg.Hull Y.val T := by
  let x : (C.hull K).Obj := ⟨K,Table.Hull.base⟩
  let y₀ : (D.hull T).Obj := ⟨T,Table.Hull.base⟩
  obtain ⟨Z,hZ⟩ := p.equiv.total.1 (p.left.yoneda.obj x)
  obtain ⟨Y,⟨m⟩⟩ := (p.right.collapse hd.1 hd.2).dense Z
  have hm : p.right.model.dg.Match (p.right.yoneda.obj Y) Z := m
  have hY : p.equiv.carries (p.left.yoneda.obj x) (p.right.yoneda.obj Y) :=
    p.equiv.replete (Table.Match.refl _ _) hm.rev hZ
  let r := p.descend hc hd
  have hy : r.carries x Y := p.carries hc hd hY
  obtain ⟨X,hX⟩ := r.total.2 y₀
  have hx : (C.hull K).dg.Hull x X := Table.Hull.generator K X
  have gen : (D.hull T).dg.Hull Y y₀ := r.into_hull hy hX hx
  exact ⟨Y,hY,Y.property,Table.Hull.ambient_of_internal_sameCone21 hcone gen⟩

#print axioms carries_finite_generator21
end HigherReconstruction.PointRecovery.Morita.OnPerfect

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_finiteGenerator21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) :
    ∃ Y : (T₀).supported.Obj,
      p.equiv.carries (p.left.yoneda.obj (S₀).marked) (p.right.yoneda.obj Y) ∧
      (T₀).model.dg.Hull (T₀).residue Y.val ∧
      (T₀).model.dg.Hull Y.val (T₀).residue := by
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz L
  let V := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' M
  exact p.carries_finite_generator21
    (U.eligible nz) (V.eligible nz') (V.all_pre nz').2

#print axioms actualCanonicalGivenPerf_finiteGenerator21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
