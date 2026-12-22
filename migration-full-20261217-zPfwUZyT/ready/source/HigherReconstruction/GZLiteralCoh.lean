
import HigherReconstruction.GZLiteralGamma
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

abbrev literalDG (E : CoefficientDifferential (k:=k) q) : DG k := (coefficientAmbient E).dg

def cycleRead (E : CoefficientDifferential (k:=k) q) : Coh.Z (literalDG E) →ₗ[k] ZeroArray k q :=
  ((degreeProjection 0).comp (span (coefficientGrading E)).subtype).comp (Coh.Z (literalDG E)).subtype

theorem cycleRead_expand (E : CoefficientDifferential (k:=k) q) (x : Coh.Z (literalDG E)) :
    extendLinear 0 (cycleRead E x) = x.val.val :=
  extend_project 0 (show homogeneous 0 x.val.val from x.property.1)

def asCycle (E : CoefficientDifferential (k:=k) q) (x : ZeroArray k q) : Coh.Z (literalDG E) :=
  let H : extendLinear 0 x ∈ (coefficientGrading E).C 0 := extend_homogeneous 0 x
  Coh.cycle (literalDG E) ⟨extendLinear 0 x,contains (coefficientGrading E) 0 H⟩ H

theorem asCycle_read (E : CoefficientDifferential (k:=k) q) (x : ZeroArray k q) :
    cycleRead E (asCycle E x) = x := project_extend 0 x

theorem cycleRead_inj (E : CoefficientDifferential (k:=k) q) : Function.Injective (cycleRead E) := by
  intro x y h
  exact Subtype.ext (Subtype.ext ((cycleRead_expand E x).symm.trans
    ((congrArg (extendLinear 0) h).trans (cycleRead_expand E y))))

def cycleCoordinates (E : CoefficientDifferential (k:=k) q) : Coh.Z (literalDG E) ≃ₗ[k] ZeroArray k q :=
  LinearEquiv.ofBijective (cycleRead E) ⟨cycleRead_inj E,fun x => ⟨asCycle E x,asCycle_read E x⟩⟩

theorem cycleCoordinates_mul (E : CoefficientDifferential (k:=k) q) (x y : Coh.Z (literalDG E)) :
    cycleCoordinates E ((Coh.cycles (literalDG E)).mul x y) =
      zeroMul (cycleCoordinates E x) (cycleCoordinates E y) := by
  change degreeProjection 0 (prod x.val.val y.val.val) = zeroMul (cycleRead E x) (cycleRead E y)
  rw [zeroMul,cycleRead_expand,cycleRead_expand]

theorem cycle_boundaries_image (E : CoefficientDifferential (k:=k) q) :
    (Coh.B (literalDG E)).map (cycleCoordinates E).toLinearMap = boundariesZero E := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,h⟩ := (Coh.bd_iff (literalDG E) x).mp hx
    have HU : homogeneous (-1) u.val := hu
    refine ⟨degreeProjection (-1) u.val,?_⟩
    change degreeProjection 0 (E.d (extendLinear (-1) (degreeProjection (-1) u.val))) =
      degreeProjection 0 x.val.val
    rw [extend_project (-1) HU]
    exact congrArg (degreeProjection 0) (congrArg Subtype.val h).symm
  · rintro ⟨u,rfl⟩
    let a := extendLinear (-1) u
    have ha : a ∈ (coefficientGrading E).C (-1) := extend_homogeneous (-1) u
    let v : (literalDG E).T := ⟨a,contains (coefficientGrading E) (-1) ha⟩
    have hv : v ∈ (literalDG E).gr.C (-1) := ha
    let z := Coh.cycle (literalDG E) ((literalDG E).gr.d v) ((literalDG E).gr.shift hv)
    exact ⟨z,(Coh.bd_iff (literalDG E) z).mpr ⟨v,hv,rfl⟩,rfl⟩

def actualH0 (E : CoefficientDifferential (k:=k) q) :
    (Coh.algebra (literalDG E)).carrier.T ≃ₐ[k] (hZeroAlgebra E).T :=
  Bilin.descend (Coh.two (literalDG E)) (boundaryIdeal E) (cycleCoordinates E)
    (cycleCoordinates_mul E) (cycle_boundaries_image E)

theorem actualH0_class (E : CoefficientDifferential (k:=k) q) (x : Coh.Z (literalDG E)) :
    actualH0 E (Coh.classOf (literalDG E) x) = (boundariesZero E).mkQ (cycleRead E x) := rfl

#print axioms actualH0
#print axioms actualH0_class
end HigherReconstruction.PCDual.GZ.Literal

