import D5ActualRelativePullOriginalFreeSplit

/-! The original *same* section unit (not an abstract unmarked ring map)
canonically pulls all old Kar endomorphisms and its distinguished O-projector. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g U T) (hc : η.IsCanonicalPullbackUnit)

def originalCanonicalLiftOfEnd81 (e : End U) : End T :=
  End.of (η.fromCanonical (η.precomposeOriginalModule e.asHom) hc)

theorem originalCanonicalLiftOfEnd_reads81 (e : End U) (W : X.Opens) (x : chartSections W U) :
    (η.originalCanonicalLiftOfEnd81 hc e).asHom.val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x) =
      η.nat.app (op W) (e.asHom.val.app (op W) x) :=
  congrArg (fun ξ : NativeActualRelativeSectionUnit g U T => ξ.nat.app (op W) x)
    (η.fromCanonical_reads (η.precomposeOriginalModule e.asHom) hc)

include hc in
private theorem sameEndOnOriginalScalars81 {a b : End T}
    (h : ∀ (W : X.Opens) (x : chartSections W U),
      a.asHom.val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x) =
      b.asHom.val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x)) : a = b := by
  apply (hc T).1
  apply eq_of_nat
  ext W x
  exact h W.unop x

def originalCanonicalEndRingHom81 : End U →+* End T where
  toFun := η.originalCanonicalLiftOfEnd81 hc
  map_one' := by
    apply sameEndOnOriginalScalars81 η hc
    intro W x
    exact η.originalCanonicalLiftOfEnd_reads81 hc 1 W x
  map_zero' := by
    apply sameEndOnOriginalScalars81 η hc
    intro W x
    exact (η.originalCanonicalLiftOfEnd_reads81 hc 0 W x).trans ((η.nat.app (op W)).hom.map_zero)
  map_mul' a b := by
    apply sameEndOnOriginalScalars81 η hc
    intro W x
    refine (η.originalCanonicalLiftOfEnd_reads81 hc (a*b) W x).trans ?_
    change η.nat.app (op W) (a.asHom.val.app (op W) (b.asHom.val.app (op W) x)) =
      (η.originalCanonicalLiftOfEnd81 hc a).asHom.val.app (op (g ⁻¹ᵁ W))
        ((η.originalCanonicalLiftOfEnd81 hc b).asHom.val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x))
    rw [η.originalCanonicalLiftOfEnd_reads81 hc b W x, η.originalCanonicalLiftOfEnd_reads81 hc a]
  map_add' a b := by
    apply sameEndOnOriginalScalars81 η hc
    intro W x
    refine (η.originalCanonicalLiftOfEnd_reads81 hc (a+b) W x).trans ?_
    change η.nat.app (op W) (a.asHom.val.app (op W) x + b.asHom.val.app (op W) x) =
      (η.originalCanonicalLiftOfEnd81 hc a).asHom.val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x) +
      (η.originalCanonicalLiftOfEnd81 hc b).asHom.val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x)
    rw [η.originalCanonicalLiftOfEnd_reads81 hc a, η.originalCanonicalLiftOfEnd_reads81 hc b]
    exact (η.nat.app (op W)).hom.map_add _ _

theorem originalCanonicalEnd_preserves_namedFree81
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X) :
    η.originalCanonicalEndRingHom81 hc (End.of (p ≫ j)) =
      End.of (η.pullOriginalFreeProjection hc p ≫ η.pullOriginalFreeInclusion j) := by
  apply sameEndOnOriginalScalars81 η hc
  intro W x
  refine (η.originalCanonicalLiftOfEnd_reads81 hc (End.of (p ≫ j)) W x).trans ?_
  change η.nat.app (op W) (j.val.app (op W) (p.val.app (op W) x)) =
    (η.pullOriginalFreeInclusion j).val.app (op (g ⁻¹ᵁ W))
      ((η.pullOriginalFreeProjection hc p).val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x))
  rw [η.pullOriginalFreeProjection_reads hc p]
  exact (η.pullOriginalFreeInclusion_reads j W (p.val.app (op W) x)).symm

#print axioms originalCanonicalEndRingHom81
#print axioms originalCanonicalEnd_preserves_namedFree81
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
