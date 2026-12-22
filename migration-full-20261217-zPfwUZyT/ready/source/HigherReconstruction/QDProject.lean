import HigherReconstruction.QDCoordinates

/-!
# Projection of the differential and its ordinary quasi-isomorphism

The target derivative is zero extension followed by the original
derivative followed by restriction, i.e. projection of differentials
onto paths avoiding e. There is no assumption that zero extension
is a chain map.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)

namespace Model
variable {q e} (M : Model q e D)

open HigherReconstruction.PCTensor

def differential : Module.End k (q.Miss e → k) :=
  M.select.comp (A.pc.d.comp M.extend)

theorem differential_apply (g : q.Miss e → k) (p : q.Miss e) :
    M.differential g p = M.extend g (A.d (M.b p.val)) := rfl

theorem differential_coord (f : Dual k D.cuts.ground) :
    M.differential (M.coord f) = M.coord (D.cuts.survivor.d f) := by
  rw [differential,LinearMap.comp_apply,LinearMap.comp_apply,← M.coord_cut]
  have he : D.cuts.cut (A.pc.d (M.extend (M.coord f))) =
      D.cuts.survivor.d (D.cuts.cut (M.extend (M.coord f))) := rfl
  rw [he,M.coord_inv]

theorem differential_select (f : Dual k V) :
    M.differential (M.select f) = M.select (A.pc.d f) := by
  rw [← M.coord_cut f,M.differential_coord,← M.coord_cut (A.pc.d f)]
  rfl

def deleted : Grading k (q.Miss e → k) where
  C n := (A.pc.C n).map M.select
  d := M.differential
  sq := by
    intro g
    obtain ⟨f,rfl⟩ := M.coord_onto g
    rw [M.differential_coord,M.differential_coord,D.cuts.survivor.sq,map_zero]
  shift := by
    rintro n _ ⟨f,hf,rfl⟩
    exact ⟨_,A.pc.shift hf,(M.differential_select f).symm⟩

theorem coord_grade {n : ℤ} {f : Dual k D.cuts.ground} :
    M.coord f ∈ M.deleted.C n ↔ f ∈ D.cuts.survivor.C n := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,M.coord_inj ((M.coord_cut g).trans he)⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,hg,(M.coord_cut g).symm⟩

def project : Chain D.bar M.deleted where
  f := M.coord.comp D.cuts.project.f
  graded := by intro n x hx; exact M.coord_grade.mpr (D.cuts.project.graded hx)
  comm := by
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    exact (congrArg M.coord (D.cuts.project.comm x)).trans (M.differential_coord _).symm

theorem project_apply (x : D.corners.pieces.Total) :
    M.project.f x = M.select (x 0) := M.coord_cut _

theorem project_coeff (x : D.corners.pieces.Total) (p : q.Miss e) :
    M.project.f x p = x 0 (M.b p.val) := by rw [M.project_apply];rfl

theorem project_onto : Function.Surjective M.project.f :=
  M.coord_onto.comp D.cuts.onto_all

theorem project_onto_degree {n : ℤ} {f : q.Miss e → k} (hf : f ∈ M.deleted.C n) :
    ∃ x ∈ D.bar.C n, M.project.f x = f := by
  obtain ⟨g,rfl⟩ := M.coord_onto f
  obtain ⟨x,hx,he⟩ := D.cuts.onto (M.coord_grade.mp hf)
  exact ⟨x,hx,congrArg M.coord he⟩

theorem project_quasi : QuasiIso M.project := by
  apply ConeExact.quasiIso
  intro n a b ha hb hda hdb
  obtain ⟨g,rfl⟩ := M.coord_onto b
  have hdg : D.cuts.survivor.d g = D.cuts.project.f a :=
    M.coord_inj ((M.differential_coord g).symm.trans hdb)
  obtain ⟨u,v,hu,hv,he,he'⟩ := M.quasi.cone n a g ha (M.coord_grade.mp hb) hda hdg
  refine ⟨u,M.coord v,hu,M.coord_grade.mpr hv,he,?_⟩
  change M.coord g = M.coord (D.cuts.project.f u) + M.differential (M.coord v)
  rw [he',map_add,M.differential_coord]

#print axioms project_onto_degree
#print axioms project_quasi
end Model
end HigherReconstruction.PCDual.Path
