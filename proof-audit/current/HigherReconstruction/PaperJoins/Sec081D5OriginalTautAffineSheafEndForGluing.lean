import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! X in this file is ONE actual original affine intersection, not the total
resolution. A splitting of the tautological bundle there comes from finite
projectivity. Evaluation recovers EVERY local sheaf endomorphism from its
top-chart operator. No global End comparison or gluing axiom is an input. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped BigOperators

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
universe u
set_option autoImplicit false

private abbrev chartTop22 (X : Scheme.{u}) : X.Opensᵒᵖ := op (⊤ : X.Opens)
private abbrev chartScal22 (X : Scheme.{u}) : Type u := X.presheaf.obj (chartTop22 X)
private abbrev chartVec22 {X : Scheme.{u}} (U : X.Modules) :
    ModuleCat (chartScal22 X) := U.val.obj (chartTop22 X)
private abbrev chartUnit22 (X : Scheme.{u}) := SheafOfModules.unit X.ringCatSheaf
private def chartInc22 {X : Scheme.{u}} (W : X.Opensᵒᵖ) : chartTop22 X ⟶ W :=
  (homOfLE (le_top : W.unop ≤ (⊤ : X.Opens))).op

private def chartSect22 {X : Scheme.{u}} (U : X.Modules) (v : chartVec22 U) : U.sections :=
  U.val.sectionsMk (fun W => U.val.map (chartInc22 W) v) (by
    intro W W' f
    let G : X.Opensᵒᵖ ⥤ Type u := U.val.presheaf ⋙ forget AddCommGrpCat
    let v' : G.obj (chartTop22 X) := v
    change G.map f (G.map (chartInc22 W) v') = G.map (chartInc22 W') v'
    exact (FunctorToTypes.map_comp_apply G (chartInc22 W) f v').symm.trans
      (congrArg (fun h : chartTop22 X ⟶ W' => G.map h v') (Subsingleton.elim _ _)))

private theorem chartSect_top22 {X : Scheme.{u}} (U : X.Modules) (v : chartVec22 U) :
    (chartSect22 U v).val (chartTop22 X) = v := by
  let G : X.Opensᵒᵖ ⥤ Type u := U.val.presheaf ⋙ forget AddCommGrpCat
  let v' : G.obj (chartTop22 X) := v
  calc
    _ = G.map (chartInc22 (chartTop22 X)) v' := rfl
    _ = G.map (𝟙 (chartTop22 X)) v' := congrArg
      (fun h : chartTop22 X ⟶ chartTop22 X => G.map h v') (Subsingleton.elim _ _)
    _ = v' := FunctorToTypes.map_id_apply G v'

private def chartColumn22 {X : Scheme.{u}} (U : X.Modules) (v : chartVec22 U) :
    chartUnit22 X ⟶ U := U.unitHomEquiv.symm (chartSect22 U v)

private theorem chartColumn_top22 {X : Scheme.{u}} (U : X.Modules) (v : chartVec22 U) :
    ((chartColumn22 U v).val.app (chartTop22 X)).hom (1 : chartScal22 X) = v :=
  (congrArg (fun s : U.sections => s.val (chartTop22 X))
    (U.unitHomEquiv.apply_symm_apply (chartSect22 U v))).trans (chartSect_top22 U v)

private theorem chartUnit_ext22 {X : Scheme.{u}} (U : X.Modules)
    (f g : chartUnit22 X ⟶ U)
    (h : (f.val.app (chartTop22 X)).hom (1 : chartScal22 X) =
      (g.val.app (chartTop22 X)).hom (1 : chartScal22 X)) : f = g := by
  apply U.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro W
  let d := chartInc22 W
  exact ((U.unitHomEquiv f).property d).symm.trans
    ((congrArg (fun v : chartVec22 U => U.val.map d v) h).trans ((U.unitHomEquiv g).property d))

private theorem chartColumn_smul22 {X : Scheme.{u}} {U : X.Modules}
    (f : chartUnit22 X ⟶ U) (s : chartScal22 X) :
    (f.val.app (chartTop22 X)).hom s =
      s • (f.val.app (chartTop22 X)).hom (1 : chartScal22 X) :=
  (congrArg (f.val.app (chartTop22 X)).hom (mul_one s).symm).trans
    ((f.val.app (chartTop22 X)).hom.map_smul s (1 : chartScal22 X))

variable {X : Scheme.{u}} {U : X.Modules} {n : ℕ}
  (j : Fin n → (chartUnit22 X ⟶ U)) (p : Fin n → (U ⟶ chartUnit22 X))

/-- Extension on the original chart of an arbitrary local operator, via the
actual restrictions of the bundle and its local finite projective frame. -/
def originalTautAffineSheafEnd22 (A : Module.End (chartScal22 X) (chartVec22 U)) : U ⟶ U :=
  ∑ k, p k ≫ chartColumn22 U (A (((j k).val.app (chartTop22 X)).hom (1 : chartScal22 X)))

/-- This gives exactly the requested operator on ALL sections of this chart. -/
theorem originalTautAffineSheafEnd_read22 (split : (∑ k, p k ≫ j k) = 𝟙 U)
    (A : Module.End (chartScal22 X) (chartVec22 U)) :
    ((originalTautAffineSheafEnd22 j p A).val.app (chartTop22 X)).hom = A := by
  apply LinearMap.ext
  intro w
  let ev : (U ⟶ U) →+ chartVec22 U :=
    { toFun := fun e => (e.val.app (chartTop22 X)).hom w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have e := congrArg ev split
  rw [map_sum] at e
  change (∑ k, ((j k).val.app (chartTop22 X)).hom (((p k).val.app (chartTop22 X)).hom w)) = w at e
  change ev (∑ k, p k ≫ chartColumn22 U (A (((j k).val.app (chartTop22 X)).hom (1 : chartScal22 X)))) = A w
  rw [map_sum]
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans ((map_sum A _ _).symm.trans (congrArg A e))
  let s : chartScal22 X := ((p k).val.app (chartTop22 X)).hom w
  change ((chartColumn22 U (A (((j k).val.app (chartTop22 X)).hom (1 : chartScal22 X)))).val.app
    (chartTop22 X)).hom s = A (((j k).val.app (chartTop22 X)).hom s)
  calc
    _ = s • A (((j k).val.app (chartTop22 X)).hom (1 : chartScal22 X)) :=
      (chartColumn_smul22 _ s).trans (congrArg (fun v : chartVec22 U => s • v) (chartColumn_top22 U _))
    _ = A (s • ((j k).val.app (chartTop22 X)).hom (1 : chartScal22 X)) := (A.map_smul s _).symm
    _ = _ := congrArg A (chartColumn_smul22 (j k) s).symm

/-- On the same chart, the local section endomorphism determines the whole
sheaf morphism. Apply also on the double intersection, where the same split
restricts. Bijectivity here is proved, not received as a hypothesis. -/
theorem originalTautAffineSheafEnd_unique22 (split : (∑ k, p k ≫ j k) = 𝟙 U)
    (f g : U ⟶ U) (h : (f.val.app (chartTop22 X)).hom = (g.val.app (chartTop22 X)).hom) :
    f = g := by
  have hj (k : Fin n) : j k ≫ f = j k ≫ g := by
    apply chartUnit_ext22 U
    exact DFunLike.congr_fun h (((j k).val.app (chartTop22 X)).hom (1 : chartScal22 X))
  calc
    f = (∑ k, p k ≫ j k) ≫ f := by rw [split, Category.id_comp]
    _ = ∑ k, p k ≫ (j k ≫ f) := Preadditive.sum_comp' _ _ _ _
    _ = ∑ k, p k ≫ (j k ≫ g) := Finset.sum_congr rfl (fun k _ => congrArg (fun e => p k ≫ e) (hj k))
    _ = (∑ k, p k ≫ j k) ≫ g := (Preadditive.sum_comp' _ _ _ _).symm
    _ = g := by rw [split, Category.id_comp]

/-- The input to original sheaf-Hom descent on this cover: every chart
operator, not only a restriction of a preselected global arrow, is represented. -/
theorem originalTautAffineSheafEnd_existsUnique22 (split : (∑ k, p k ≫ j k) = 𝟙 U)
    (A : Module.End (chartScal22 X) (chartVec22 U)) :
    ∃! f : U ⟶ U, (f.val.app (chartTop22 X)).hom = A :=
  ⟨originalTautAffineSheafEnd22 j p A, originalTautAffineSheafEnd_read22 j p split A,
    fun _f hf => originalTautAffineSheafEnd_unique22 j p split _ _
      (hf.trans (originalTautAffineSheafEnd_read22 j p split A).symm)⟩

#print axioms originalTautAffineSheafEnd_existsUnique22
#print axioms originalTautAffineSheafEnd_read22
#print axioms originalTautAffineSheafEnd_unique22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
