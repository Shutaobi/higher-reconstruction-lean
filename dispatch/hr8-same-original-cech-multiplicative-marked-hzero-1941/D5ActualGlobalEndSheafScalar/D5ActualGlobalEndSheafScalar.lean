import D5ActualSectionsRestrictionOver

/-! Multiplication by a genuine global structure section acts on
the same module sheaf T. Its chart read is literal scalar
multiplication by the actual restricted global section. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualGlobalEnd_scalar (T : X.Modules) (a : chartRing (⊤ : X.Opens)) : T ⟶ T where
  val :=
    { app := fun W => ModuleCat.ofHom
        ((nativeActualOpenRingRestriction ⊤ (unop W) le_top a) •
          (LinearMap.id : Module.End (chartRing (unop W)) (chartSections (unop W) T)))
      naturality := by
        intro W Z f
        apply ConcreteCategory.hom_ext
        intro x
        change (nativeActualOpenRingRestriction ⊤ (unop Z) le_top a) • (T.val.map f x) =
          T.val.map f ((nativeActualOpenRingRestriction ⊤ (unop W) le_top a) • x)
        have h := nativeActualOpenRingRestriction_comp_apply
          (⊤ : X.Opens) (unop W) (unop Z) le_top f.unop.le a
        have hf : (homOfLE (show unop Z ≤ unop W from f.unop.le)).op = f := Subsingleton.elim _ _
        have t := (nativeActualSectionsRestriction (unop W) (unop Z) f.unop.le T).map_smul
          (nativeActualOpenRingRestriction ⊤ (unop W) le_top a) x
        change T.val.map (homOfLE (show unop Z ≤ unop W from f.unop.le)).op
              ((nativeActualOpenRingRestriction ⊤ (unop W) le_top a) • x) =
            (nativeActualOpenRingRestriction (unop W) (unop Z) f.unop.le
              (nativeActualOpenRingRestriction ⊤ (unop W) le_top a)) •
              (T.val.map (homOfLE (show unop Z ≤ unop W from f.unop.le)).op x) at t
        rw [hf] at t
        exact (congrArg (fun b : chartRing (unop Z) => b • (T.val.map f x)) h).trans t.symm }

theorem nativeActualGlobalEnd_scalar_reads (T : X.Modules) (a : chartRing (⊤ : X.Opens))
    (W : X.Opens) (x : chartSections W T) :
    evalLinear W T (nativeActualGlobalEnd_scalar T a) x =
      (nativeActualOpenRingRestriction ⊤ W le_top a) • x := rfl

#print axioms nativeActualGlobalEnd_scalar
#print axioms nativeActualGlobalEnd_scalar_reads
end HigherReconstruction.D5ActualAffine
end
