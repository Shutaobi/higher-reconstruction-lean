import D5ActualMarkedUnitSplitSheafReadback
import Mathlib.Topology.Sheaves.Stalks

/-! The true affine section-to-germ map for the same structure-sheaf
summand and the same T. The stalk below is the underlying additive
stalk of the given sheaf, not an imposed section localization. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualAddStalkFunctor (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.toPresheaf X.ringCatSheaf.val ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X:=TopCat.of X) x

def nativeActualAddGerm (T : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U) :
    T.val.presheaf.obj (op U) ⟶ (nativeActualAddStalkFunctor x).obj T :=
  TopCat.Presheaf.germ (X:=TopCat.of X) T.val.presheaf U x hx

theorem nativeActualAddStalk_germ {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (x : X) (hx : x ∈ U) (s : chartSections U M) :
    (nativeActualAddStalkFunctor x).map f (nativeActualAddGerm M U x hx s) =
      nativeActualAddGerm N U x hx (f.val.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (X:=TopCat.of X) U x hx
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.val).map f.val) s

def nativeActualStalkUnitGerm (x : X) :
    (nativeActualAddStalkFunctor x).obj (nativeStructureModule X) :=
  TopCat.Presheaf.Γgerm (X:=TopCat.of X) (nativeStructureModule X).val.presheaf x (1 : chartRing (⊤ : X.Opens))

theorem nativeActualStalkUnitGerm_fromChart (U : X.Opens) (x : X) (hx : x ∈ U) :
    nativeActualAddGerm (nativeStructureModule X) U x hx (1 : chartRing U) =
      nativeActualStalkUnitGerm x := by
  have h := TopCat.Presheaf.Γgerm_res_apply (X:=TopCat.of X) (nativeStructureModule X).val.presheaf
    (i:=homOfLE (le_top : U ≤ ⊤)) x hx (1 : chartRing (⊤ : X.Opens))
  have h₁ : (nativeStructureModule X).val.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (1 : chartRing (⊤ : X.Opens)) = (1 : chartRing U) :=
    PresheafOfModules.unit_map_one X.ringCatSheaf.val (homOfLE (le_top : U ≤ ⊤)).op
  rw [h₁] at h
  exact h

theorem nativeOriginalFreeSplit_stalk
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : T ⟶ T) (split : j ≫ p = 𝟙 (nativeStructureModule X)) (marked : p ≫ j = e₀)
    (x : X) :
    ((nativeActualAddStalkFunctor x).map j ≫ (nativeActualAddStalkFunctor x).map p =
        𝟙 ((nativeActualAddStalkFunctor x).obj (nativeStructureModule X))) ∧
      ((nativeActualAddStalkFunctor x).map p ≫ (nativeActualAddStalkFunctor x).map j =
        (nativeActualAddStalkFunctor x).map e₀) := by
  constructor
  · calc
      _ = (nativeActualAddStalkFunctor x).map (j ≫ p) :=
        ((nativeActualAddStalkFunctor x).map_comp j p).symm
      _ = (nativeActualAddStalkFunctor x).map (𝟙 (nativeStructureModule X)) :=
        congrArg (fun h : nativeStructureModule X ⟶ nativeStructureModule X =>
          (nativeActualAddStalkFunctor x).map h) split
      _ = _ := (nativeActualAddStalkFunctor x).map_id _
  · rw [← Functor.map_comp, marked]

theorem nativeOriginalFreeInclusion_stalk_readsChartUnit
    {T : X.Modules} (j : nativeStructureModule X ⟶ T)
    (U : X.Opens) (x : X) (hx : x ∈ U) :
    (nativeActualAddStalkFunctor x).map j (nativeActualStalkUnitGerm x) =
      nativeActualAddGerm T U x hx (j.val.app (op U) (1 : chartRing U)) := by
  rw [← nativeActualStalkUnitGerm_fromChart U x hx]
  exact nativeActualAddStalk_germ j U x hx (1 : chartRing U)

#print axioms nativeActualAddStalk_germ
#print axioms nativeActualStalkUnitGerm_fromChart
#print axioms nativeOriginalFreeSplit_stalk
#print axioms nativeOriginalFreeInclusion_stalk_readsChartUnit

end HigherReconstruction.D5ActualAffine
end
