import HigherReconstruction.PaperJoins.Sec085RepresentedTestReplaceConeVertex
import HigherReconstruction.PaperJoins.Sec085StrictNativeDGPreservesActualConnectingArrow

/-! Changing the cone vertex by a *specified* homotopy equivalence fixes
the first object pair. The actual degree-one connecting arrow obeys
δ'·u = δ, with no unspecified sign or triangle isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower DiagonalTriangle DiagonalClasses
universe u v w
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1150000
variable {k : Type u} [Field k] {O : Type w} {T : Table.{u,v,w} k O}
  {X Y Z Z' W : O} (t : T.Test X Y Z) (v : T.ZMap Z Z' 0)

theorem actualReplaceConeVertexEvaluatesOnSameClass85 (n : ℤ)
    (a : H (mappingCone (Table.post W t.f)) n) :
    onH ((t.replaceConeVertex85 v).check W) n a =
      T.comp (zero_add n) (Table.degreeZero v) (onH (t.check W) n a) := by
  rw [← Table.postH]
  obtain ⟨b,rfl⟩ := (exacts _ _).mkQ_surjective a
  change onH ((t.replaceConeVertex85 v).check W) n (cls (mappingCone (Table.post W t.f)) n b) =
    onH (Table.post W v) n (onH (t.check W) n (cls (mappingCone (Table.post W t.f)) n b))
  simp only [onH_cls]
  apply congrArg (cls (T.hom W Z') n)
  apply Subtype.ext
  let e : (-1:ℤ)+(n+1)=n := by omega
  change T.m (zero_add n) (T.m (zero_add (0:ℤ)) v.val t.i.val) b.val.1 +
    T.m e (T.m (zero_add (-1:ℤ)) v.val t.h) b.val.2 =
    T.m (zero_add n) v.val (T.m (zero_add n) t.i.val b.val.1 + T.m e t.h b.val.2)
  rw [map_add]
  exact congrArg₂ HAdd.hAdd
    (T.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n) v.val t.i.val b.val.1)
    (T.reassoc (zero_add (-1:ℤ)) e e (zero_add n) v.val t.h b.val.2)

theorem actualConeVertexRetargetPreservesSpecifiedConnectingClass85
    (ht : t.represents) (hs : (t.replaceConeVertex85 v).represents) :
    T.comp (add_zero (0+1:ℤ)) (actualNativeTestConnectingClass31 (t.replaceConeVertex85 v) hs)
      (Table.degreeZero v) = actualNativeTestConnectingClass31 t ht := by
  obtain ⟨a,ha⟩ := (onH_bij (t.check Z) (ht Z) 0).surjective (T.ident Z)
  have e : onH ((t.replaceConeVertex85 v).check Z) 0 a = Table.degreeZero v := by
    rw [actualReplaceConeVertexEvaluatesOnSameClass85, ha, (Table.unitH (Table.degreeZero v)).2]
  calc
    _ = actualNativeConeProjectionH31 (Table.post Z (t.replaceConeVertex85 v).f) 0 a := by
      rw [actualNativeTestProjection_matchesCompNormalized31 (t.replaceConeVertex85 v) hs, e]
    _ = actualNativeTestConnectingClass31 t ht := by
      change actualNativeConeProjectionH31 (Table.post Z t.f) 0 a = actualNativeTestConnectingClass31 t ht
      rw [actualNativeTestProjection_matchesCompNormalized31 t ht, ha,
        (Table.unitH (actualNativeTestConnectingClass31 t ht)).2]

#print axioms actualReplaceConeVertexEvaluatesOnSameClass85
#print axioms actualConeVertexRetargetPreservesSpecifiedConnectingClass85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
