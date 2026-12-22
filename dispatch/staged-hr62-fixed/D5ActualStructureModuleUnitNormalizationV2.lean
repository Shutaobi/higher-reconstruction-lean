import D5ActualStructureModuleFiniteProjective
import D5ActualAtlasSectionsRestriction

/-! The structure-sheaf unit is literal, and its value and endomorphism
multiplier commute with the actual Zariski restriction. For a given
actual split O→T→O, the resulting scalar normalization uses that same
unit, not a projective-coordinate frame or a newly chosen T. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeStructureModule_unit_restrict (U W : X.Opens) (h : W ≤ U) :
    nativeActualSectionsRestriction U W h (nativeStructureModule X) (1 : chartRing U) =
      (1 : chartRing W) :=
  PresheafOfModules.unit_map_one X.ringCatSheaf.val (homOfLE h).op

theorem nativeStructureModule_actualEnd_reads_multiplier (U : X.Opens)
    (f : nativeStructureModule X ⟶ nativeStructureModule X) (r : chartRing U) :
    evalLinear U (nativeStructureModule X) f r =
      r * (show chartRing U from evalLinear U (nativeStructureModule X) f (1 : chartRing U)) := by
  have h := (evalLinear U (nativeStructureModule X) f).map_smul r (1 : chartRing U)
  change evalLinear U (nativeStructureModule X) f (r * (1 : chartRing U)) =
    r * (show chartRing U from evalLinear U (nativeStructureModule X) f (1 : chartRing U)) at h
  simpa only [mul_one] using h

theorem nativeStructureModule_actualEnd_multiplier_restrict (U W : X.Opens) (h : W ≤ U)
    (f : nativeStructureModule X ⟶ nativeStructureModule X) :
    nativeActualSectionsRestriction U W h (nativeStructureModule X)
        (evalLinear U (nativeStructureModule X) f (1 : chartRing U)) =
      evalLinear W (nativeStructureModule X) f (1 : chartRing W) := by
  have hunit : (nativeStructureModule X).val.map (homOfLE h).op
      (1 : chartRing U) = (1 : chartRing W) :=
    PresheafOfModules.unit_map_one X.ringCatSheaf.val (homOfLE h).op
  have he := evalLinear_restrict U W h (nativeStructureModule X) f (1 : chartRing U)
  rw [hunit] at he
  exact he.symm

theorem nativeStructureModule_actualSplit_unit (T : X.Modules)
    (up : nativeStructureModule X ⟶ T) (down : T ⟶ nativeStructureModule X)
    (split : up ≫ down = 𝟙 (nativeStructureModule X)) (U : X.Opens) :
    down.val.app (op U) (up.val.app (op U) (1 : chartRing U)) = (1 : chartRing U) :=
  congrArg (fun f : nativeStructureModule X ⟶ nativeStructureModule X =>
    evalLinear U (nativeStructureModule X) f (1 : chartRing U)) split

theorem nativeStructureModule_actualSplit_normalizes_scalar (T : X.Modules)
    (up : nativeStructureModule X ⟶ T) (down : T ⟶ nativeStructureModule X)
    (split : up ≫ down = 𝟙 (nativeStructureModule X)) (U : X.Opens) (a : chartRing U) :
    down.val.app (op U) (a • up.val.app (op U) (1 : chartRing U)) = a := by
  calc
    down.val.app (op U) (a • up.val.app (op U) (1 : chartRing U)) =
      a • down.val.app (op U) (up.val.app (op U) (1 : chartRing U)) :=
      (down.val.app (op U)).hom.map_smul a (up.val.app (op U) (1 : chartRing U))
    _ = a := by
      rw [nativeStructureModule_actualSplit_unit T up down split U]
      change a * 1 = a
      exact mul_one a

#print axioms nativeStructureModule_unit_restrict
#print axioms nativeStructureModule_actualEnd_reads_multiplier
#print axioms nativeStructureModule_actualEnd_multiplier_restrict
#print axioms nativeStructureModule_actualSplit_unit
#print axioms nativeStructureModule_actualSplit_normalizes_scalar

end HigherReconstruction.D5ActualAffine
end
