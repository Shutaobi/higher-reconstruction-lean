import HigherReconstruction.PaperJoins.Sec085CanonicalOldWorldNativeIncomingInverseAndGradeReads
import HigherReconstruction.PaperJoins.Sec085EveryStrictDGFunctorPreservesActualRepresentedTests
import HigherReconstruction.PaperJoins.Sec085GenuineOldPeriodicDGCoordinateRead

/-! The triangle in the old full subcategory came from its ambient
category. Here the *same* three labels and same signed arrows have an
actual represented Test in the full source's own raw chain table. This
does not claim that the inclusion of an arbitrary full subcategory
admits an inverse or that other ambient objects have representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.PointRecovery.Morita HigherReconstruction.Periodic.Cat
open DiagonalTower (Chain)
open DiagonalClasses (onH onH_cls exacts)
universe u v
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 1500000
variable {k : Type u} [Field k] {O : Type v} (S : Table.{u,u,v} k O) (P : O → Prop)

def actualNativeFullSourceStrictInclusion85 :
    Table.StrictConeFunctor31 (S.full (Subtype.val : Subtype P → O)) S Subtype.val where
  map X Y := Chain.id (S.hom X.val Y.val)
  unit _ := rfl
  comp _ _ _ := rfl

def actualNativeFullSourceStrictToOwnChains85 :
    Table.StrictConeFunctor31 (S.full (Subtype.val : Subtype P → O))
      (((actualNativeTableOldWorld85 S).B.full P).chain.table) id where
  map X Y := (actualNativeTableOldWorldWrite85 S).map X.val Y.val
  unit X := (actualNativeTableOldWorldWrite85 S).unit X.val
  comp e x y := (actualNativeTableOldWorldWrite85 S).comp e x y

theorem actualFullInclusionKeepsExactMarkedHStar85 (X Y : Subtype P) (n : ℤ)
    (a : (S.full (Subtype.val : Subtype P → O)).Hom X Y n) :
    onH ((actualNativeFullSourceStrictInclusion85 S P).map X Y) n a = a := by
  obtain ⟨x,rfl⟩ := (exacts (S.hom X.val Y.val) n).mkQ_surjective a
  let g := (actualNativeFullSourceStrictInclusion85 S P).map X Y
  have he : DiagonalClasses.onCycles g n x = x := Subtype.ext rfl
  exact (onH_cls g x).trans
    (congrArg (fun z => (exacts (S.hom X.val Y.val) n).mkQ z) he)

theorem actualFullOldWorldThreeArrowTestInOwnChains85 {X Y Z : Subtype P}
    {a : ((actualNativeTableOldWorld85 S).G.full P).Hom X Y}
    {b : ((actualNativeTableOldWorld85 S).G.full P).Hom Y Z}
    {c : ((actualNativeTableOldWorld85 S).G.full P).Hom Z X}
    (h : ((actualNativeTableOldWorld85 S).G.full P).Triangle a b c) :
    ∃ t : (((actualNativeTableOldWorld85 S).B.full P).chain.table).Test X Y Z, ∃ ht : t.represents,
      a = (((actualNativeTableOldWorld85 S).B.full P).gradeClass X Y 0 (Table.degreeZero t.f)).val ∧
      b = (((actualNativeTableOldWorld85 S).B.full P).gradeClass Y Z 0 (Table.degreeZero t.i)).val ∧
      c = (((actualNativeTableOldWorld85 S).B.full P).gradeClass Z X (0+1)
        (actualNativeTestConnectingClass31 t ht)).val := by
  let i := actualNativeFullSourceStrictInclusion85 S P
  let j := actualNativeFullSourceStrictToOwnChains85 S P
  let A := (actualNativeTableOldWorld85 S).B.full P
  obtain ⟨p,hp,ha,hb,hc⟩ := h.dist.dist
  let s : (S.full (Subtype.val : Subtype P → O)).Test X Y Z := ⟨p.f,p.i,p.h,p.dh⟩
  have hs : s.represents := fun V => hp V.val
  have hi : (i.pushTest s).represents := actualEveryStrictDGMapPreservesRepresentedTests85 s i hs
  let d : (S.full (Subtype.val : Subtype P → O)).Hom Z X (0+1) :=
    actualNativeTestConnectingClass31 s hs
  let d₀ : S.Hom Z.val X.val (0+1) := d
  have hdi : d₀ = actualNativeTestConnectingClass31 p hp := by
    calc
      d₀ = onH (i.map Z X) (0+1) d :=
        (actualFullInclusionKeepsExactMarkedHStar85 S P Z X (0+1) d).symm
      _ = actualNativeTestConnectingClass31 (i.pushTest s) hi :=
        actualEveryStrictDGMapPreservesConnectingClass85 s i hs
      _ = _ := rfl
  let t := j.pushTest s
  have ht : t.represents := actualEveryStrictDGMapPreservesRepresentedTests85 s j hs
  have hdj : onH (j.map Z X) (0+1) d = actualNativeTestConnectingClass31 t ht :=
    actualEveryStrictDGMapPreservesConnectingClass85 s j hs
  have hgrade : (A.gradeClass Z X (0+1) (onH (j.map Z X) (0+1) d)).val =
      (actualNativeTestPeriodicGrade31 S Z.val X.val (0+1) d₀).val := by
    change ((actualNativeTableOldWorld85 S).B.gradeClass Z.val X.val (0+1)
      (onH ((actualNativeTableOldWorldWrite85 S).map Z.val X.val) (0+1) d₀)).val = _
    exact actualCanonicalOldWriteCohomGradeRead85 S Z.val X.val (0+1) d₀
  refine ⟨t,ht,?_,?_,?_⟩
  · exact ha.trans (actualCanonicalOldWriteCohomGradeRead85 S X.val Y.val 0 (Table.degreeZero p.f)).symm
  · exact hb.trans (actualCanonicalOldWriteCohomGradeRead85 S Y.val Z.val 0 (Table.degreeZero p.i)).symm
  · calc
      c = (actualNativeTestPeriodicGrade31 S Z.val X.val (0+1) (actualNativeTestConnectingClass31 p hp)).val := hc
      _ = (actualNativeTestPeriodicGrade31 S Z.val X.val (0+1) d₀).val :=
        congrArg (fun x : S.Hom Z.val X.val (0+1) =>
          (actualNativeTestPeriodicGrade31 S Z.val X.val (0+1) x).val) hdi.symm
      _ = (A.gradeClass Z X (0+1) (onH (j.map Z X) (0+1) d)).val := hgrade.symm
      _ = _ := congrArg (fun x : A.chain.table.Hom Z X (0+1) =>
        (A.gradeClass Z X (0+1) x).val) hdj

#print axioms actualFullInclusionKeepsExactMarkedHStar85
#print axioms actualFullOldWorldThreeArrowTestInOwnChains85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
