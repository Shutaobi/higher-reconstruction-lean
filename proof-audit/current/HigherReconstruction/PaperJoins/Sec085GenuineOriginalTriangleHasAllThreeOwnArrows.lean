import HigherReconstruction.PaperJoins.Sec085SpecifiedConeVertexRetargetReadsConnectingClass
import HigherReconstruction.PaperJoins.Sec085MarkedConeVertexAutomorphismAndChainRepresentative
import HigherReconstruction.PaperJoins.Sec085OwnNativeRepresentedTestIsActualThreeArrowTriangle

/-! Original geometric triangles are represented in the *own* raw dg
table on all three given arrows, even when the ambient embedding is not
onto on objects, does not have a strict inverse and is only quasi on
Hom complexes. The available TR3 data are exactly K.model D .fill. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalClasses (exacts)
universe u v
set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 1800000
variable {k : Type u} [Field k] {O : Type v}
  {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
  (A : DG k C) (rd : GenuineOldPeriodicDGRead85 A) (fill : C.Fill)
  {X Y Z : O} {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X}

include rd fill in
theorem actualGenuineOriginalTriangleHasOwnTestOnAllThreeSpecifiedArrows85 (h : C.Triangle a b c) :
    ∃ t : A.chain.table.Test X Y Z, ∃ ht : t.represents,
      a = (A.gradeClass X Y 0 (Table.degreeZero t.f)).val ∧
      b = (A.gradeClass Y Z 0 (Table.degreeZero t.i)).val ∧
      c = (A.gradeClass Z X (0+1) (actualNativeTestConnectingClass31 t ht)).val := by
  obtain ⟨l,hl⟩ := (A.gradeClass X Y 0).surjective ⟨a,h.ga⟩
  obtain ⟨f,rfl⟩ := (exacts _ _).mkQ_surjective l
  have haf : (A.gradeClass X Y 0 (Table.degreeZero f)).val = a := congrArg Subtype.val hl
  obtain ⟨s,eqf,hs⟩ := ((actualGenuineOldReadImpliesConeConvention85 A rd) X Y Z f).mp
    ⟨b,c,haf.symm ▸ h⟩
  have ha : (A.gradeClass X Y 0 (Table.degreeZero s.f)).val = a :=
    (congrArg (fun r => (A.gradeClass X Y 0 (Table.degreeZero r)).val) eqf).trans haf
  let b₀ := (A.gradeClass Y Z 0 (Table.degreeZero s.i)).val
  let c₀ := (A.gradeClass Z X (0+1) (actualNativeTestConnectingClass31 s hs)).val
  have t : C.Triangle a b₀ c₀ :=
    ha ▸ (actualOwnTableRepresentedTestIsOriginalThreeArrowTriangle85 A rd s hs)
  obtain ⟨v,hb,hc⟩ := actualChosenConeVertexAutomorphismKeepsBothSquares85 fill t h
  obtain ⟨m,hm⟩ := actualSpecifiedOldIsoHasMarkedChainRepresentatives85 A v
  have hm' : (A.gradeClass Z Z 0 (Table.degreeZero m.f)).val = v.hom := hm
  let s' := s.replaceConeVertex85 m.f
  have hs' : s'.represents := s.replaceConeVertexRepresents85 hs m
  let d' := actualNativeTestConnectingClass31 s' hs'
  let w := (A.gradeClass Z X (0+1) d').val
  have j : (A.gradeClass Y Z 0 (Table.degreeZero s'.i)).val = C.mul b₀ v.hom := by
    have e : Table.degreeZero s'.i =
        A.chain.table.comp (zero_add (0:ℤ)) (Table.degreeZero m.f) (Table.degreeZero s.i) :=
      (A.chain.table.comp_cls (zero_add (0:ℤ)) m.f s.i).symm
    exact ((congrArg (fun y => (A.gradeClass Y Z 0 y).val) e).trans
      (A.grade_comp (zero_add (0:ℤ)) (Table.degreeZero m.f) (Table.degreeZero s.i))).trans
        (congrArg (C.mul b₀) hm')
  have d : C.mul v.hom w = c₀ := by
    calc
      _ = C.mul (A.gradeClass Z Z 0 (Table.degreeZero m.f)).val w :=
          congrArg (fun l => C.mul l w) hm'.symm
      _ = (A.gradeClass Z X (0+1)
          (A.chain.table.comp (add_zero (0+1:ℤ)) d' (Table.degreeZero m.f))).val :=
            (A.grade_comp (add_zero (0+1:ℤ)) d' (Table.degreeZero m.f)).symm
      _ = _ := congrArg (fun z => (A.gradeClass Z X (0+1) z).val)
        (actualConeVertexRetargetPreservesSpecifiedConnectingClass85 s m.f hs hs')
  refine ⟨s',hs',ha.symm,(j.trans hb).symm,?_⟩
  change c = w
  calc
    c = C.mul (C.mul v.inv v.hom) c := by rw [v.right,C.one_mul]
    _ = C.mul v.inv (C.mul v.hom c) := C.assoc _ _ _
    _ = C.mul v.inv (C.mul v.hom w) := congrArg (C.mul v.inv) (hc.trans d.symm)
    _ = w := by rw [← C.assoc,v.right,C.one_mul]

#print axioms actualGenuineOriginalTriangleHasOwnTestOnAllThreeSpecifiedArrows85
end HigherReconstruction.Periodic.Cat.DG
end
