import D5ActualStructureModuleUnitNormalization

/-! A free split of the marked action on actual chart sections. The
inclusion comes from the ordinary structure-sheaf unit, not one of the KM
projective-ratio line frames. Once its unit section agrees, the two original
restriction squares follow with no independent projection transition. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

structure ActualMarkedUnitSplitAt (T : X.Modules) (e₀ : T ⟶ T) (U : X.Opens) where
  inclusion : chartRing U →ₗ[chartRing U] chartSections U T
  projection : chartSections U T →ₗ[chartRing U] chartRing U
  retract : projection.comp inclusion = LinearMap.id
  marked : inclusion.comp projection = evalLinear U T e₀

namespace ActualMarkedUnitSplitAt
variable {T : X.Modules} {e₀ : T ⟶ T} {U W : X.Opens}

theorem inclusion_apply_unit (s : ActualMarkedUnitSplitAt T e₀ U) (a : chartRing U) :
    s.inclusion a = a • s.inclusion (1 : chartRing U) := by
  have h := s.inclusion.map_smul a (1 : chartRing U)
  change s.inclusion (a * 1) = a • s.inclusion (1 : chartRing U) at h
  simpa only [mul_one] using h

theorem inclusion_injective (s : ActualMarkedUnitSplitAt T e₀ U) :
    Function.Injective s.inclusion := by
  apply Function.LeftInverse.injective (g := s.projection)
  intro a
  exact LinearMap.congr_fun s.retract a

private theorem actualRestriction_smulUnit (h : W ≤ U) (a : chartRing U)
    (x : chartSections U T) :
    nativeActualSectionsRestriction U W h T (a • x) =
      (nativeActualSectionsRestriction U W h (nativeStructureModule X) a : chartRing W) •
        nativeActualSectionsRestriction U W h T x := by
  letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
  exact (show chartSections U T →ₗ[chartRing U] chartSections W T from
    nativeActualSectionsRestriction U W h T).map_smul a x

theorem inclusion_restrict (s : ActualMarkedUnitSplitAt T e₀ U)
    (t : ActualMarkedUnitSplitAt T e₀ W) (h : W ≤ U)
    (unitAgrees : nativeActualSectionsRestriction U W h T (s.inclusion (1 : chartRing U)) =
      t.inclusion (1 : chartRing W)) (a : chartRing U) :
    nativeActualSectionsRestriction U W h T (s.inclusion a) =
      t.inclusion (nativeActualSectionsRestriction U W h (nativeStructureModule X) a) := by
  calc
    _ = nativeActualSectionsRestriction U W h T (a • s.inclusion (1 : chartRing U)) :=
      congrArg (nativeActualSectionsRestriction U W h T) (s.inclusion_apply_unit a)
    _ = _ • nativeActualSectionsRestriction U W h T (s.inclusion (1 : chartRing U)) :=
      actualRestriction_smulUnit h a _
    _ = _ • t.inclusion (1 : chartRing W) := congrArg (fun v =>
      (nativeActualSectionsRestriction U W h (nativeStructureModule X) a : chartRing W) • v)
      unitAgrees
    _ = _ := (t.inclusion_apply_unit _).symm

theorem projection_restrict (s : ActualMarkedUnitSplitAt T e₀ U)
    (t : ActualMarkedUnitSplitAt T e₀ W) (h : W ≤ U)
    (unitAgrees : nativeActualSectionsRestriction U W h T (s.inclusion (1 : chartRing U)) =
      t.inclusion (1 : chartRing W)) (x : chartSections U T) :
    nativeActualSectionsRestriction U W h (nativeStructureModule X) (s.projection x) =
      t.projection (nativeActualSectionsRestriction U W h T x) := by
  apply t.inclusion_injective
  calc
    _ = nativeActualSectionsRestriction U W h T (s.inclusion (s.projection x)) :=
      (s.inclusion_restrict t h unitAgrees (s.projection x)).symm
    _ = nativeActualSectionsRestriction U W h T (evalLinear U T e₀ x) :=
      congrArg (nativeActualSectionsRestriction U W h T) (LinearMap.congr_fun s.marked x)
    _ = evalLinear W T e₀ (nativeActualSectionsRestriction U W h T x) := by
      simpa only [nativeActualSectionsRestriction_apply] using
        (evalLinear_restrict U W h T e₀ x).symm
    _ = _ := (LinearMap.congr_fun t.marked _).symm

#print axioms inclusion_apply_unit
#print axioms inclusion_injective
#print axioms inclusion_restrict
#print axioms projection_restrict

end ActualMarkedUnitSplitAt
end HigherReconstruction.D5ActualAffine
end
