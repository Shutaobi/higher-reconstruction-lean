import HigherReconstruction.DiagonalDualGenerated
import HigherReconstruction.DiagonalDualHomGrade

/-!
# Identify both source complexes with actual homogeneous Hom

All maps here are the identity on the S-linear operators. In particular
they do not change Yoneda's comparison by an abstract automorphism.
-/

namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalEnd DiagonalPoint DiagonalCurved DiagonalRight DiagonalResidue
open DiagonalRect DiagonalHom DiagonalPhi DiagonalMixed DiagonalWeights DiagonalDual DiagonalTower
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
   (F : MvPowerSeries I (Periodic k))

theorem delta_degree_iff (n : ℤ) (f : Module.End (S k I) (Base k I)) :
    f ∈ homPart (diagonal F) (diagonal F) n ↔ deg n f :=
  vector_iff (extB k I) (weight _) (extB k I) (weight _) n f

def asEnd : Chain (endComplex F) (hom (diagonal F) (diagonal F)) where
  app n := {
    toFun f := ⟨f.val,(delta_degree_iff F n f.val).mpr f.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  comm n x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    refine (hom_apply _ _ _ _ _).trans ?_
    exact (inc_d F n x z).symm

theorem end_bij (n : ℤ) : Function.Bijective ((asEnd F).app n) :=
  ⟨fun _ _ e => Subtype.ext (congrArg (fun t : (hom (diagonal F) (diagonal F)).X n => t.val) e),
    fun y => ⟨⟨y.val,(delta_degree_iff F n y.val).mp y.property⟩,rfl⟩⟩

theorem stage_degree_iff (r : ℕ) (n : ℤ) (f : Maps k I) :
    f ∈ homPart (deltaRProbe F r).obj (diagonal F) n ↔ columns deg (axes I) n f := by
  have h := graded_columns (deltaProbe F)
    (fun i : I ⊕ I => (X i : Coeff k I)^(r+1)) (axes I) n f
  have e : (fun m (g : Module.End (S k I) (Base k I)) =>
    g ∈ homPart (deltaProbe F).obj (deltaProbe F).obj m) = deg :=
    funext fun m => funext fun g => propext (delta_degree_iff F m g)
  rw [← e]
  exact h

def asHom (r : ℕ) : Chain ((homTower F).stage r) (hom (deltaRProbe F r).obj (diagonal F)) where
  app n := {
    toFun f := ⟨f.val,(stage_degree_iff F r n f.val).mpr
      ((hom_stage F r n f.val).mpr ⟨f,rfl⟩)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  comm n x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    refine (hom_apply _ _ _ _ _).trans ?_
    change (diagonal F).D (x.val z) - twist n (x.val ((deltaStage F r).d z)) =
      (((homTower F).stage r).d n x).val z
    rw [deltaStage_D]
    exact (hom_d F r n x z).symm

theorem hom_bij (r : ℕ) (n : ℤ) : Function.Bijective ((asHom F r).app n) := by
  constructor
  · intro x y h
    exact Subtype.ext (congrArg (fun t : (hom (deltaRProbe F r).obj (diagonal F)).X n => t.val) h)
  · intro y
    obtain ⟨x,hx⟩ := (hom_stage F r n y.val).mp ((stage_degree_iff F r n y.val).mp y.property)
    exact ⟨x,Subtype.ext hx⟩

theorem asHom_quasi (r : ℕ) : Quasi (asHom F r) :=
  DiagonalTriangle.bij_quasi _ _ (hom_bij F r)

#print axioms asEnd
#print axioms end_bij
#print axioms stage_degree_iff
#print axioms asHom_quasi
end
end HigherReconstruction.DiagonalDualProbe
