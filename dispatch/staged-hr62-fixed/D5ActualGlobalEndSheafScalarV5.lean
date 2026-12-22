import D5ActualSectionsRestrictionOver

/-! Multiplication by a genuine global structure section acts on
the same module sheaf T. Its chart read is literal scalar
multiplication by the actual restricted global section. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem nativeActualCommRingCat_mul_comm (R : CommRingCat.{u}) (x y : R) :
    x * y = y * x :=
  @mul_comm R (inferInstanceAs (CommMagma R)) x y

private def nativeActualGlobalEnd_localScalar
    (T : X.Modules) (W : X.Opens) (r : chartRing W) : Module.End (chartRing W) (chartSections W T) where
  toFun := fun x => r • x
  map_add' x y := smul_add r x y
  map_smul' b x := by
    change r • (b • x) = b • (r • x)
    let R : CommRingCat.{u} := X.presheaf.obj (op W)
    have commute : r * b = b * r := nativeActualCommRingCat_mul_comm R r b
    calc
      r • (b • x) = (r * b) • x := (mul_smul r b x).symm
      _ = (b * r) • x := congrArg (fun c : chartRing W => c • x) commute
      _ = b • (r • x) := mul_smul b r x

def nativeActualGlobalEnd_scalar (T : X.Modules) (a : chartRing (⊤ : X.Opens)) : T ⟶ T where
  val :=
    { app := fun W => ModuleCat.ofHom
        (nativeActualGlobalEnd_localScalar T (unop W) (nativeActualOpenRingRestriction ⊤ (unop W) le_top a))
      naturality := by
        intro U' V' f
        apply ConcreteCategory.hom_ext
        intro x'
        let U : X.Opens := unop U'
        let V : X.Opens := unop V'
        let x : chartSections U T := x'
        let y : chartSections V T := T.val.map f x
        let r : chartRing U := nativeActualOpenRingRestriction ⊤ U le_top a
        let s : chartRing V := nativeActualOpenRingRestriction ⊤ V le_top a
        change s • y = T.val.map f (r • x)
        let h : V ≤ U := f.unop.le
        have sameArrow : (homOfLE h).op = f := Subsingleton.elim _ _
        have scalar := nativeActualOpenRingRestriction_comp_apply (⊤ : X.Opens) U V le_top h a
        change s = X.ringCatSheaf.val.map (homOfLE h).op r at scalar
        rw [sameArrow] at scalar
        exact (congrArg (fun b : chartRing V => b • y) scalar).trans (T.val.map_smul f r x).symm }

theorem nativeActualGlobalEnd_scalar_reads (T : X.Modules) (a : chartRing (⊤ : X.Opens))
    (W : X.Opens) (x : chartSections W T) :
    evalLinear W T (nativeActualGlobalEnd_scalar T a) x =
      (nativeActualOpenRingRestriction ⊤ W le_top a) • x := rfl

#print axioms nativeActualGlobalEnd_scalar
#print axioms nativeActualGlobalEnd_scalar_reads
end HigherReconstruction.D5ActualAffine
end
