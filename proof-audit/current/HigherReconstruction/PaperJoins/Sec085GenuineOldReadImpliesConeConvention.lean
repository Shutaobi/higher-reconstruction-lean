import HigherReconstruction.PaperJoins.Sec085GenuineOldPeriodicDGCoordinateRead
import HigherReconstruction.PaperJoins.Sec085EveryStrictDGFunctorPreservesActualRepresentedTests
import HigherReconstruction.DiagonalBRTVMarkedConeClass31

/-! A genuine all-three original coordinate read already implies the
first-arrow cone convention. An ambient represented Test restricts
to the full image without requiring density. The reverse direction
uses genuine strict Test transport, not the false claim that an
arbitrary full image detects every ambient test object. Hence the
selected source's first-arrow cone predicate is not an extra freely
chosen model field once its genuine coordinate reading is given. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalClasses (onH onH_cls)
universe u v
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {k : Type u} [Field k] {O : Type v}
variable {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
variable (A : DG k C)

theorem actualGenuineOldReadImpliesConeConvention85
    (rd : GenuineOldPeriodicDGRead85 A) : A.ConeConvention := by
  obtain ⟨S,T,E,gr,read,tri⟩ := rd.coordinates
  let e : Table.StrictConeFunctor31 A.chain.table T E.obj :=
    { map := E.arrow.f, unit := E.arrow.one, comp := E.arrow.mul }
  intro X Y Z f
  constructor
  · rintro ⟨b,c,h⟩
    obtain ⟨s,hs,ha,_,_⟩ := tri.mp h
    let s₀ : (T.full E.obj).Test X Y Z := ⟨s.f,s.i,s.h,s.dh⟩
    have hs₀ : s₀.represents := fun B => hs (E.obj B)
    have hc₀ : Table.degreeZero s₀.f = onH (E.arrow.f X Y) 0 (Table.degreeZero f) := by
      change Table.degreeZero s.f = onH (E.arrow.f X Y) 0 (Table.degreeZero f)
      apply (gr X Y 0).injective
      exact Subtype.ext (ha.symm.trans (read X Y 0 (Table.degreeZero f)))
    have h₀ : (T.full E.obj).ConeOverClass31
      (onH (E.arrow.f X Y) 0 (Table.degreeZero f)) Z := ⟨s₀,hc₀,hs₀⟩
    have hA := (E.arrow.coneOverClass31 (Table.degreeZero f) Z).mpr h₀
    exact (Table.coneOverClass31_hasCone f Z).mp hA
  · rintro ⟨s,hf,hs⟩
    let s' := e.pushTest s
    have hs' : s'.represents := actualEveryStrictDGMapPreservesRepresentedTests85 s e hs
    have he : Table.degreeZero s'.f = onH (E.arrow.f X Y) 0 (Table.degreeZero f) := by
      rw [← hf]
      exact (onH_cls (E.arrow.f X Y) s.f).symm
    refine ⟨(gr Y Z 0 (Table.degreeZero s'.i)).val,
      (gr Z X (0+1) (actualNativeTestConnectingClass31 s' hs')).val,?_⟩
    apply tri.mpr
    refine ⟨s',hs',?_,rfl,rfl⟩
    exact (read X Y 0 (Table.degreeZero f)).trans
      (congrArg (fun z => (gr X Y 0 z).val) he.symm)

#print axioms actualGenuineOldReadImpliesConeConvention85
end HigherReconstruction.Periodic.Cat.DG
end
