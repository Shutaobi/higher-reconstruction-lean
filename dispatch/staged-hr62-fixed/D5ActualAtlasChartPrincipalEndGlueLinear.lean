import D5ActualAtlasChartPrincipalEndGlueValue

/-! The actual chart gluing preserves linearity over the original
section ring on each smaller subopen of the given chart in X. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeOriginalChartBasicEndFamily
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {j : Spec A ⟶ X}
  [IsOpenImmersion j] {T : X.Modules}
variable (e : NativeOriginalChartBasicEndFamily j T)
variable (W : X.Opens) (hW : W ≤ j.opensRange)

def gluedLinear : Module.End (chartRing W) (chartSections W T) where
  toFun := e.gluedValue W hW
  map_add' x y := by
    apply nativeActualSection_eq_of_chartBasicReads j W hW T
    intro i
    let V := nativeActualChartBasicOpen j i.val
    letI : Module (chartRing W) (chartSections V T) := nativeActualSectionModule W V i.property T
    let r : chartSections W T →ₗ[chartRing W] chartSections V T :=
      nativeActualSectionsRestriction W V i.property T
    change r (e.gluedValue W hW (x+y)) = r (e.gluedValue W hW x + e.gluedValue W hW y)
    calc
      _ = e.on i.val (r (x+y)) := e.gluedValue_reads W hW (x+y) i
      _ = e.on i.val (r x + r y) := congrArg (e.on i.val) (r.map_add x y)
      _ = e.on i.val (r x) + e.on i.val (r y) := (e.on i.val).map_add _ _
      _ = r (e.gluedValue W hW x) + r (e.gluedValue W hW y) :=
        congrArg₂ (· + ·) (e.gluedValue_reads W hW x i).symm (e.gluedValue_reads W hW y i).symm
      _ = _ := (r.map_add (e.gluedValue W hW x) (e.gluedValue W hW y)).symm
  map_smul' a x := by
    apply nativeActualSection_eq_of_chartBasicReads j W hW T
    intro i
    let r := nativeActualSectionsRestriction W (nativeActualChartBasicOpen j i.val) i.property T
    let b := (X.ringCatSheaf.val.map (homOfLE i.property).op).hom a
    have scalar (y : chartSections W T) : r (a • y) = b • r y :=
      T.val.map_smul (homOfLE i.property).op a y
    change r (e.gluedValue W hW (a • x)) = r (a • e.gluedValue W hW x)
    calc
      _ = e.on i.val (r (a • x)) := e.gluedValue_reads W hW (a • x) i
      _ = e.on i.val (b • r x) := congrArg (e.on i.val) (scalar x)
      _ = b • e.on i.val (r x) := (e.on i.val).map_smul _ _
      _ = b • r (e.gluedValue W hW x) :=
        congrArg (fun z : chartSections (nativeActualChartBasicOpen j i.val) T => b • z)
          (e.gluedValue_reads W hW x i).symm
      _ = _ := (scalar (e.gluedValue W hW x)).symm

theorem gluedLinear_apply (x : chartSections W T) :
    e.gluedLinear W hW x = e.gluedValue W hW x := rfl

#print axioms gluedLinear
#print axioms gluedLinear_apply
end HigherReconstruction.D5ActualAffine.NativeOriginalChartBasicEndFamily
end
