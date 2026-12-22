import D5ActualMarkedScalarBasis

/-! On an arbitrary open the local O-coefficients of the same marked
endomorphism glue. They agree on every actual overlap because the same
j is injective there; no independently chosen transition maps or agreed
arrows on all non-affine opens are supplied. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualMarkedScalarBasis
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}
variable {j : nativeStructureModule X ⟶ T} {e : End T}
variable (B : NativeActualMarkedScalarBasis I j e)

def localScalar (W : X.Opens) (x : chartSections W T) (i : B.Below W) : chartRing (B.V i.val) :=
  B.project i.val (nativeActualSectionsRestriction W (B.V i.val) i.property T x)

theorem localScalar_reads (W : X.Opens) (x : chartSections W T) (i : B.Below W) :
    j.val.app (op (B.V i.val)) (B.localScalar W x i) =
      evalLinear (B.V i.val) T e (nativeActualSectionsRestriction W (B.V i.val) i.property T x) :=
  B.marked i.val _

theorem localScalar_refines
    (W : X.Opens) (x : chartSections W T) (i : B.Below W)
    (V : X.Opens) (h : V ≤ B.V i.val) :
    j.val.app (op V) ((nativeStructureModule X).val.map (homOfLE h).op (B.localScalar W x i)) =
      evalLinear V T e (nativeActualSectionsRestriction W V (h.trans i.property) T x) := by
  calc
    _ = T.val.map (homOfLE h).op (j.val.app (op (B.V i.val)) (B.localScalar W x i)) :=
      PresheafOfModules.naturality_apply j.val (homOfLE h).op (B.localScalar W x i)
    _ = T.val.map (homOfLE h).op
          (evalLinear (B.V i.val) T e (nativeActualSectionsRestriction W (B.V i.val) i.property T x)) :=
      congrArg (fun y : chartSections (B.V i.val) T => T.val.map (homOfLE h).op y)
        (B.localScalar_reads W x i)
    _ = evalLinear V T e (nativeActualSectionsRestriction (B.V i.val) V h T
          (nativeActualSectionsRestriction W (B.V i.val) i.property T x)) :=
      (evalLinear_restrict (B.V i.val) V h T e _).symm
    _ = _ := congrArg (evalLinear V T e)
      (nativeActualSectionsRestriction_comp_apply W (B.V i.val) V i.property h T x).symm

theorem localScalar_compatible (W : X.Opens) (x : chartSections W T) :
    TopCat.Presheaf.IsCompatible (X:=TopCat.of X) (nativeStructureModule X).val.presheaf
      (fun i : B.Below W => B.V i.val) (B.localScalar W x) := by
  intro i k
  let V := B.V i.val ⊓ B.V k.val
  let hi : V ≤ B.V i.val := inf_le_left
  let hk : V ≤ B.V k.val := inf_le_right
  change (nativeStructureModule X).val.map (homOfLE hi).op (B.localScalar W x i) =
    (nativeStructureModule X).val.map (homOfLE hk).op (B.localScalar W x k)
  apply B.inclusion_injective V
  exact (B.localScalar_refines W x i V hi).trans (B.localScalar_refines W x k V hk).symm

include B in
theorem scalarFactor_existsUnique (W : X.Opens) (x : chartSections W T) :
    ∃! a : chartRing W, j.val.app (op W) a = evalLinear W T e x := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) :=
    ⟨(nativeStructureModule X).val.presheaf, (nativeStructureModule X).isSheaf⟩
  obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' (fun i : B.Below W => B.V i.val)
    W (fun i => homOfLE i.property) (B.cover W) (B.localScalar W x) (B.localScalar_compatible W x)
  have read : j.val.app (op W) a = evalLinear W T e x := by
    apply B.section_eq_of_basis W
    intro i
    let V := B.V i.val
    let f : op W ⟶ op V := (homOfLE i.property).op
    calc
      _ = j.val.app (op V) ((nativeStructureModule X).val.map f a) :=
        (PresheafOfModules.naturality_apply j.val f a).symm
      _ = j.val.app (op V) (B.localScalar W x i) :=
        congrArg (fun b : chartRing V => j.val.app (op V) b) (ha i)
      _ = evalLinear V T e (nativeActualSectionsRestriction W V i.property T x) := B.localScalar_reads W x i
      _ = _ := evalLinear_restrict W V i.property T e x
  exact ⟨a, read, fun b hb => B.inclusion_injective W (hb.trans read.symm)⟩

def globalScalarFactor (W : X.Opens) (x : chartSections W T) : chartRing W :=
  (B.scalarFactor_existsUnique W x).exists.choose

theorem globalScalarFactor_reads (W : X.Opens) (x : chartSections W T) :
    j.val.app (op W) (B.globalScalarFactor W x) = evalLinear W T e x :=
  (B.scalarFactor_existsUnique W x).exists.choose_spec

#print axioms localScalar_refines
#print axioms localScalar_compatible
#print axioms scalarFactor_existsUnique
#print axioms globalScalarFactor_reads
end HigherReconstruction.D5ActualAffine.NativeActualMarkedScalarBasis
end
