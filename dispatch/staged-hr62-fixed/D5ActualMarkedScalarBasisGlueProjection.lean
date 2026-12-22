import D5ActualMarkedScalarBasisGlueValue

/-! The unique global scalar read from the actual basis is linear and
natural, and hence is an actual morphism T→O. Both marked composites
are proved for the original global j and e, not for a new local splitting. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualMarkedScalarBasis
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}
variable {j : nativeStructureModule X ⟶ T} {e : End T}
variable (B : NativeActualMarkedScalarBasis I j e)

def scalarFactorLinear (W : X.Opens) : chartSections W T →ₗ[chartRing W] chartRing W where
  toFun := B.globalScalarFactor W
  map_add' x y := by
    apply B.inclusion_injective W
    let jW : chartRing W →ₗ[chartRing W] chartSections W T := (j.val.app (op W)).hom
    change jW (B.globalScalarFactor W (x + y)) =
      jW (B.globalScalarFactor W x + B.globalScalarFactor W y)
    rw [jW.map_add]
    calc
      _ = evalLinear W T e (x + y) := B.globalScalarFactor_reads W (x + y)
      _ = evalLinear W T e x + evalLinear W T e y := (evalLinear W T e).map_add x y
      _ = _ := congrArg₂ (· + ·) (B.globalScalarFactor_reads W x).symm (B.globalScalarFactor_reads W y).symm
  map_smul' r x := by
    apply B.inclusion_injective W
    let jW : chartRing W →ₗ[chartRing W] chartSections W T := (j.val.app (op W)).hom
    change jW (B.globalScalarFactor W (r • x)) = jW (r • B.globalScalarFactor W x)
    rw [jW.map_smul]
    calc
      _ = evalLinear W T e (r • x) := B.globalScalarFactor_reads W (r • x)
      _ = r • evalLinear W T e x := (evalLinear W T e).map_smul r x
      _ = _ := congrArg (fun y : chartSections W T => r • y) (B.globalScalarFactor_reads W x).symm

theorem scalarFactor_natural (U W : X.Opens) (h : W ≤ U) (x : chartSections U T) :
    B.globalScalarFactor W (T.val.map (homOfLE h).op x) =
      (nativeStructureModule X).val.map (homOfLE h).op (B.globalScalarFactor U x) := by
  apply B.inclusion_injective W
  let f : op U ⟶ op W := (homOfLE h).op
  calc
    _ = evalLinear W T e (T.val.map f x) := B.globalScalarFactor_reads W (T.val.map f x)
    _ = T.val.map f (evalLinear U T e x) := evalLinear_restrict U W h T e x
    _ = T.val.map f (j.val.app (op U) (B.globalScalarFactor U x)) :=
      congrArg (fun y : chartSections U T => T.val.map f y) (B.globalScalarFactor_reads U x).symm
    _ = _ := (PresheafOfModules.naturality_apply j.val f (B.globalScalarFactor U x)).symm

def gluedProjection : T ⟶ nativeStructureModule X where
  val :=
    { app := fun W => ModuleCat.ofHom (B.scalarFactorLinear (unop W))
      naturality := by
        intro U W f
        apply ConcreteCategory.hom_ext
        intro x
        have h := B.scalarFactor_natural (unop U) (unop W) f.unop.le x
        have hf : (homOfLE (show unop W ≤ unop U from f.unop.le)).op = f := Subsingleton.elim _ _
        rw [hf] at h
        exact h }

theorem gluedProjection_reads_basis (i : I) (x : chartSections (B.V i) T) :
    B.gluedProjection.val.app (op (B.V i)) x = B.project i x := by
  apply B.inclusion_injective (B.V i)
  exact (B.globalScalarFactor_reads (B.V i) x).trans (B.marked i x).symm

theorem gluedProjection_mark : B.gluedProjection ≫ j = e := by
  apply nativeActualGlobalEnd_ext T
  intro W x
  exact B.globalScalarFactor_reads W x

theorem gluedProjection_split : j ≫ B.gluedProjection = 𝟙 (nativeStructureModule X) := by
  apply nativeActualGlobalEnd_ext (nativeStructureModule X)
  intro W a
  apply B.inclusion_injective W
  change j.val.app (op W) (B.globalScalarFactor W (j.val.app (op W) a)) = j.val.app (op W) a
  exact (B.globalScalarFactor_reads W _).trans (B.projector_fixes_inclusion W a)

#print axioms scalarFactorLinear
#print axioms scalarFactor_natural
#print axioms gluedProjection_reads_basis
#print axioms gluedProjection_mark
#print axioms gluedProjection_split
end HigherReconstruction.D5ActualAffine.NativeActualMarkedScalarBasis
end
