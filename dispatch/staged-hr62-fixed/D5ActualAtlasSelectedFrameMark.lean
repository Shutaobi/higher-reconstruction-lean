import D5ActualAtlasSelectedFrameTensor
import D5ActualMarkedUnitSplitSheafReadback

/-! On the true original T, carry the literal marked O basis vector
and the paired projection through a genuine frame read. In particular
a new splitting at the target open is not needed. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} [DecidableEq I]
variable {T : X.Modules}

structure NativeActualFreeFrameMarked (U : X.Opens) (F : NativeActualFreeFrame I T U)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (zeroColumn : I) : Prop where
  unit : j.val.app (op U) (1 : chartRing U) = nativeActualFreeFrameVector F zeroColumn
  projection : ∀ x : chartSections U T, p.val.app (op U) x = F x zeroColumn

theorem nativeActualFreeFrameMarked_restrict [Fintype I]
    {U W : X.Opens} (h : W ≤ U) (F : NativeActualFreeFrame I T U)
    (G : NativeActualFreeFrame I T W)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (i₀ : I)
    (mark : NativeActualFreeFrameMarked U F j p i₀)
    (reads : NativeActualFreeFrameFaceReads h F G) :
    NativeActualFreeFrameMarked W G j p i₀ := by
  constructor
  · calc
      _ = nativeActualSectionsRestriction U W h T (j.val.app (op U) (1 : chartRing U)) :=
        (originalUnitInclusion_restrict j U W h).symm
      _ = nativeActualSectionsRestriction U W h T (nativeActualFreeFrameVector F i₀) :=
        congrArg (nativeActualSectionsRestriction U W h T) mark.unit
      _ = _ := reads i₀
  · intro x
    let projection : (I → chartRing W) →ₗ[chartRing W] chartRing W := LinearMap.proj i₀
    have same : (p.val.app (op W)).hom = projection.comp G.toLinearMap := by
      apply (Basis.ofEquivFun G).ext
      intro i
      rw [nativeActualFreeFrame_basisVector G i]
      change p.val.app (op W) (nativeActualFreeFrameVector G i) = G (nativeActualFreeFrameVector G i) i₀
      let φ : chartRing U →+* chartRing W := (X.presheaf.map (homOfLE h).op).hom
      have coord :
          φ (p.val.app (op U) (nativeActualFreeFrameVector F i)) = Pi.single i (1 : chartRing W) i₀ := by
        have repr : F (nativeActualFreeFrameVector F i) = Pi.single i (1 : chartRing U) :=
          F.apply_symm_apply _
        rw [mark.projection, repr]
        by_cases hi : i₀ = i
        · subst i₀
          simp
        · simp [Pi.single_apply, hi, Ne.symm hi]
      calc
        _ = p.val.app (op W) (nativeActualSectionsRestriction U W h T (nativeActualFreeFrameVector F i)) :=
          congrArg (fun y : chartSections W T => p.val.app (op W) y) (reads i).symm
        _ = φ (p.val.app (op U) (nativeActualFreeFrameVector F i)) :=
          PresheafOfModules.naturality_apply p.val (homOfLE h).op (nativeActualFreeFrameVector F i)
        _ = Pi.single i (1 : chartRing W) i₀ := coord
        _ = _ := congrFun (G.apply_symm_apply (Pi.single i (1 : chartRing W))).symm i₀
    exact LinearMap.congr_fun same x

theorem nativeActualFreeFrameMarked_inclusion_read
    {U : X.Opens} (F : NativeActualFreeFrame I T U)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (i₀ : I)
    (mark : NativeActualFreeFrameMarked U F j p i₀) (a : chartRing U) :
    F (j.val.app (op U) a) = Pi.single i₀ a := by
  have smulOne := (j.val.app (op U)).hom.map_smul a (1 : chartRing U)
  change j.val.app (op U) (a * 1) = a • j.val.app (op U) (1 : chartRing U) at smulOne
  have hj : j.val.app (op U) a = a • j.val.app (op U) (1 : chartRing U) := by
    simpa only [mul_one] using smulOne
  have repr : F (nativeActualFreeFrameVector F i₀) = Pi.single i₀ (1 : chartRing U) :=
    F.apply_symm_apply _
  rw [hj, F.map_smul, mark.unit, repr]
  funext i
  by_cases ih : i = i₀
  · subst i
    simp [smul_eq_mul]
  · simp [Pi.single_apply, ih, Ne.symm ih, smul_eq_mul]

theorem nativeActualFreeFrameMarked_projector_read
    {U : X.Opens} (F : NativeActualFreeFrame I T U)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (originalMark : p ≫ j = e₀) (i₀ : I) (mark : NativeActualFreeFrameMarked U F j p i₀)
    (x : chartSections U T) :
    F (evalLinear U T e₀ x) = Pi.single i₀ (F x i₀) := by
  have original := congrArg (fun f : T ⟶ T => evalLinear U T f x) originalMark
  change j.val.app (op U) (p.val.app (op U) x) = evalLinear U T e₀ x at original
  calc
    _ = F (j.val.app (op U) (p.val.app (op U) x)) := congrArg F original.symm
    _ = Pi.single i₀ (p.val.app (op U) x) := nativeActualFreeFrameMarked_inclusion_read F j p i₀ mark _
    _ = _ := congrArg (Pi.single i₀) (mark.projection x)

#print axioms nativeActualFreeFrameMarked_restrict
#print axioms nativeActualFreeFrameMarked_inclusion_read
#print axioms nativeActualFreeFrameMarked_projector_read
end HigherReconstruction.D5ActualAffine
end
