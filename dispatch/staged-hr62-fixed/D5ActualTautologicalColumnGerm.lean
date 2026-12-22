import D5ActualTautologicalColumns
import D5ActualOriginalFreeSplitStalk

/-! The actual sheaf path column descends to the same actual marked
stalk action. Every chart gives the identical germ for this column. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualTautologicalColumnGerm
    (j₀ : nativeStructureModule X ⟶ T) (a : T ⟶ T) (x : X) :
    (nativeActualAddStalkFunctor x).obj T :=
  (nativeActualAddStalkFunctor x).map a
    ((nativeActualAddStalkFunctor x).map j₀ (nativeActualStalkUnitGerm x))

theorem nativeActualTautologicalColumn_reads_sameGerm
    (j₀ : nativeStructureModule X ⟶ T) (a : T ⟶ T)
    (U : X.Opens) (x : X) (hx : x ∈ U) :
    nativeActualAddGerm T U x hx (nativeActualTautologicalColumn j₀ a U) =
      nativeActualTautologicalColumnGerm j₀ a x := by
  unfold nativeActualTautologicalColumnGerm
  rw [nativeOriginalFreeInclusion_stalk_readsChartUnit j₀ U x hx]
  exact (nativeActualAddStalk_germ a U x hx (j₀.val.app (op U) (1 : chartRing U))).symm

theorem nativeActualTautologicalColumns_commonGerm
    (j₀ : nativeStructureModule X ⟶ T) (a : T ⟶ T)
    (U W : X.Opens) (x : X) (hu : x ∈ U) (hw : x ∈ W) :
    nativeActualAddGerm T U x hu (nativeActualTautologicalColumn j₀ a U) =
      nativeActualAddGerm T W x hw (nativeActualTautologicalColumn j₀ a W) :=
  (nativeActualTautologicalColumn_reads_sameGerm j₀ a U x hu).trans
    (nativeActualTautologicalColumn_reads_sameGerm j₀ a W x hw).symm

#print axioms nativeActualTautologicalColumn_reads_sameGerm
#print axioms nativeActualTautologicalColumns_commonGerm
end HigherReconstruction.D5ActualAffine
end
