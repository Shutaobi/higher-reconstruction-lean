import HigherReconstruction.HRFormsReadMC

/-! Separate the faithfulness of the exterior-piece inclusion from all
actual Taylor / MC formulae. Tensoring over the field splits this map.
No splitting is used in evaluating the coefficient itself. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W n m j f : ℕ}

section
variable {K U : Type} [Field K] [AddCommGroup U] [Module K U]

theorem tensor_subspace (S : Submodule K U) (V : Type) [AddCommGroup V] [Module K V] :
    Function.Injective (S.subtype.lTensor V) := by
  have split : ∃ s : U →ₗ[K] ↥S, s.comp S.subtype = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (K:=K) (V:=↥S) (V':=U)
      S.subtype S.ker_subtype
  obtain ⟨s,hs⟩ := split
  intro x y e
  have t := congrArg (s.lTensor V) e
  rwa [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
    hs,LinearMap.lTensor_id,LinearMap.id_apply,LinearMap.id_apply] at t
end

omit [CharZero k] in
theorem visible_cut (A : Ops k) (n m : ℕ) :
    Function.Injective (A.showCut (n:=n) (m:=m)) := by
  intro x y h
  funext a
  have e := congrFun h a.val
  rw [Ops.showCut,Ops.showCut,dif_pos a.isLt,dif_pos a.isLt] at e
  exact tensor_subspace (piece k n a.val) ((A.D (-(a.val:ℤ)+1)).G m) e

variable (o : Weight.Labels I) (T : Series P W)
theorem same_cut (x y : (polyOps k o W).Zero n) (m : ℕ)
    (h : ((polyOps k o W).completed n x).val m = ((polyOps k o W).completed n y).val m) :
    ((hochOps P W).completed n (onForms o T x)).val m =
      ((hochOps P W).completed n (onForms o T y)).val m := by
  apply visible_cut (hochOps P W) n m
  rw [layer_at,layer_at,h]

#print axioms tensor_subspace
#print axioms visible_cut
#print axioms same_cut

namespace Pieces
variable (hs : Swap T) (u : Fin j → ZeroSeed k I W n)
theorem determines (hc : Core T o) (x : (polyMC k o W).obj n)
    (hu : Matches o x.val m n u) (z : (hochOps P W).SectionAt n m) :
    (hochOps P W).showCut z = readTable T hs u m ↔
      z = ((hochOps P W).completed n ((mcMap o T hs hc).app n x).val).val m := by
  rw [← read_mc o T hs u hc x hu]
  exact (visible_cut (hochOps P W) n m).eq_iff

/-- No extra finite approximation or presentation has to be supplied. -/
theorem read_exists (hc : Core T o) (x : (polyMC k o W).obj n) (m : ℕ) :
    ∃ l : ℕ, ∃ v : Fin l → ZeroSeed k I W n,
      Matches o x.val m n v ∧ ∀ z : (hochOps P W).SectionAt n m,
        (hochOps P W).showCut z = readTable T hs v m ↔
          z = ((hochOps P W).completed n ((mcMap o T hs hc).app n x).val).val m := by
  obtain ⟨l,v,hv⟩ := alphabet o x.val m n
  exact ⟨l,v,hv,determines o T hs v hc x hv⟩

#print axioms determines
#print axioms read_exists
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
