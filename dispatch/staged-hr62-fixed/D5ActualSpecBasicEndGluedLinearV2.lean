import D5ActualSpecBasicEndGluedValue

/-! The genuinely glued value from the principal opens of the given
affine chart is linear over its actual section ring. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

theorem nativeSpec_actualSection_eq_of_basicBelow
    (A : CommRingCat.{u}) (T : (Spec A).Modules) (U : (Spec A).Opens)
    (x y : chartSections U T)
    (read : ∀ i : nativeSpecBasicBelow A U,
      nativeActualSectionsRestriction U (nativeSpecBasicOpen A i.val) i.property T x =
        nativeActualSectionsRestriction U (nativeSpecBasicOpen A i.val) i.property T y) :
    x = y := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (Spec A)) := ⟨T.val.presheaf, T.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i : nativeSpecBasicBelow A U => nativeSpecBasicOpen A i.val)
    U (fun i => homOfLE i.property) (nativeSpec_cover_by_basicBelow A U) x y read

namespace NativeSpecBasicEndFamily
variable {A : CommRingCat.{u}} {T : (Spec A).Modules}
variable (e : NativeSpecBasicEndFamily A T) (U : (Spec A).Opens)

def gluedValue (x : chartSections U T) : chartSections U T :=
  (e.existsUnique_gluedValue U x).exists.choose

theorem gluedValue_reads (x : chartSections U T) (i : nativeSpecBasicBelow A U) :
    nativeActualSectionsRestriction U (nativeSpecBasicOpen A i.val) i.property T (e.gluedValue U x) =
      e.localValue U x i :=
  (e.existsUnique_gluedValue U x).exists.choose_spec i

def gluedLinear : Module.End (chartRing U) (chartSections U T) where
  toFun := e.gluedValue U
  map_add' x y := by
    apply nativeSpec_actualSection_eq_of_basicBelow A T U
    intro i
    letI : Module (chartRing U) (chartSections (nativeSpecBasicOpen A i.val) T) :=
      nativeActualSectionModule U (nativeSpecBasicOpen A i.val) i.property T
    let r : chartSections U T →ₗ[chartRing U] chartSections (nativeSpecBasicOpen A i.val) T :=
      nativeActualSectionsRestriction U (nativeSpecBasicOpen A i.val) i.property T
    change r (e.gluedValue U (x + y)) = r (e.gluedValue U x + e.gluedValue U y)
    calc
      _ = e.on i.val (r (x + y)) := e.gluedValue_reads U (x + y) i
      _ = e.on i.val (r x + r y) := congrArg (e.on i.val) (r.map_add x y)
      _ = e.on i.val (r x) + e.on i.val (r y) := (e.on i.val).map_add _ _
      _ = r (e.gluedValue U x) + r (e.gluedValue U y) :=
        congrArg₂ (· + ·) (e.gluedValue_reads U x i).symm (e.gluedValue_reads U y i).symm
      _ = _ := (r.map_add (e.gluedValue U x) (e.gluedValue U y)).symm
  map_smul' a x := by
    apply nativeSpec_actualSection_eq_of_basicBelow A T U
    intro i
    let r := nativeActualSectionsRestriction U (nativeSpecBasicOpen A i.val) i.property T
    let α := ( (Spec A).ringCatSheaf.val.map (homOfLE i.property).op).hom a
    have scalar (z : chartSections U T) : r (a • z) = α • r z :=
      T.val.map_smul (homOfLE i.property).op a z
    change r (e.gluedValue U (a • x)) = r (a • e.gluedValue U x)
    calc
      _ = e.on i.val (r (a • x)) := e.gluedValue_reads U (a • x) i
      _ = e.on i.val (α • r x) := congrArg (e.on i.val) (scalar x)
      _ = α • e.on i.val (r x) := (e.on i.val).map_smul _ _
      _ = α • r (e.gluedValue U x) := congrArg (fun v => α • v) (e.gluedValue_reads U x i).symm
      _ = _ := (scalar (e.gluedValue U x)).symm

#print axioms nativeSpec_actualSection_eq_of_basicBelow
#print axioms gluedValue_reads
#print axioms gluedLinear

end NativeSpecBasicEndFamily
end HigherReconstruction.D5ActualAffine
end
