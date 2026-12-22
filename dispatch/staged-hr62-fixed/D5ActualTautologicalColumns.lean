import D5ActualMarkedUnitSplitSheafReadback

/-! Actual normalized 0-generated sections of the very same tautological
sheaf. A word action is a morphism of this sheaf, and its column is that
action on the literal free-vertex unit. Both constructions commute with
the genuine chart restriction. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualTautologicalColumn
    (j₀ : nativeStructureModule X ⟶ T) (a : T ⟶ T) (V : X.Opens) : chartSections V T :=
  evalLinear V T a (j₀.val.app (op V) (1 : chartRing V))

theorem nativeActualTautologicalColumn_restrict
    (j₀ : nativeStructureModule X ⟶ T) (a : T ⟶ T)
    (U W : X.Opens) (h : W ≤ U) :
    nativeActualSectionsRestriction U W h T (nativeActualTautologicalColumn j₀ a U) =
      nativeActualTautologicalColumn j₀ a W := by
  let x : chartSections U T := j₀.val.app (op U) (1 : chartRing U)
  change nativeActualSectionsRestriction U W h T (evalLinear U T a x) =
    evalLinear W T a (j₀.val.app (op W) (1 : chartRing W))
  calc
    _ = evalLinear W T a (nativeActualSectionsRestriction U W h T x) :=
      (evalLinear_restrict U W h T a x).symm
    _ = _ := congrArg (fun v : chartSections W T => evalLinear W T a v)
      (originalUnitInclusion_restrict j₀ U W h)

theorem nativeActualTautologicalColumn_marked_unit
    (j₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (split : j₀ ≫ p₀ = 𝟙 (nativeStructureModule X)) (mark : p₀ ≫ j₀ = e₀)
    (V : X.Opens) :
    nativeActualTautologicalColumn j₀ e₀ V = j₀.val.app (op V) (1 : chartRing V) := by
  let s := actualMarkedUnitSplitAt_ofSameSheaf j₀ p₀ e₀ split mark V
  have hs : s.projection (s.inclusion (1 : chartRing V)) = 1 :=
    LinearMap.congr_fun s.retract (1 : chartRing V)
  change evalLinear V T e₀ (s.inclusion (1 : chartRing V)) = s.inclusion (1 : chartRing V)
  exact (LinearMap.congr_fun s.marked (s.inclusion (1 : chartRing V))).symm.trans
    (congrArg (fun r : chartRing V => s.inclusion r) hs)

theorem nativeActualTautologicalColumn_precompose_marked
    (j₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (split : j₀ ≫ p₀ = 𝟙 (nativeStructureModule X)) (mark : p₀ ≫ j₀ = e₀)
    (a : T ⟶ T) (V : X.Opens) :
    nativeActualTautologicalColumn j₀ (e₀ ≫ a) V = nativeActualTautologicalColumn j₀ a V := by
  change evalLinear V T a (nativeActualTautologicalColumn j₀ e₀ V) =
    evalLinear V T a (j₀.val.app (op V) (1 : chartRing V))
  exact congrArg (fun v : chartSections V T => evalLinear V T a v)
    (nativeActualTautologicalColumn_marked_unit j₀ p₀ e₀ split mark V)

#print axioms nativeActualTautologicalColumn_restrict
#print axioms nativeActualTautologicalColumn_marked_unit
#print axioms nativeActualTautologicalColumn_precompose_marked
end HigherReconstruction.D5ActualAffine
end
