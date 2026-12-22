import HigherReconstruction.LDTwist
import HigherReconstruction.HHBCAnchorEndpoint

/-! The actual edge is graded and its strict Taylor map commutes with
the raw differentials. There is no separate chain assumption for it. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

namespace Coordinates
variable (P : Coordinates X)

open BarMarked BarNormalizedDefect BarDesuspension HHArityCone BarStageRestriction
variable (R : Coordinates Y) (f : Edge X.val Y.val)

theorem strict_grade : Graded P.w R.w (strictEdge f P.r R.r) := by
  intro w nw j hj
  match w with
  | [] => contradiction
  | [a] =>
    change j ∈ (R.b.repr (f.f.alg (P.r (Finsupp.single a 1)))).support at hj
    rw [P.read_atom] at hj
    have he := R.coeff _ _ (f.f.grade (P.wt a)) j hj
    simp [degree,Coordinates.w,he]
  | _::_::_ => simp [strictEdge] at hj

theorem strict_read :
    R.take.comp (expand (strictEdge f P.r R.r)) = f.f.alg.toLinearMap.comp P.take := by
  rw [Coordinates.take,LinearMap.comp_assoc,corestrict_expand]
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,taylor_word,take_word]
  match w with
  | [] | _::_::_ => simp [strictEdge]
  | [a] =>
    change R.r (R.r.symm (f.f.alg (P.r (Finsupp.single a 1)))) = f.f.alg (P.b a)
    rw [LinearEquiv.apply_symm_apply,P.read_atom]

theorem strict_twist :
    (R.take.comp R.differential).comp (expand (strictEdge f P.r R.r)) =
      (R.take.comp (expand (strictEdge f P.r R.r))).comp P.differential := by
  have chain : f.f.alg.toLinearMap.comp X.val.d = Y.val.d.comp f.f.alg.toLinearMap :=
    LinearMap.ext f.f.chain
  have q : (quadratic R.w R.take).comp (expand (strictEdge f P.r R.r)) =
      quadratic P.w (R.take.comp (expand (strictEdge f P.r R.r))) := by
    rw [quadratic,quadratic,conv_pre _ _ _ (expand_is_coalgebra _),LinearMap.comp_assoc,
      parity_expand (P.strict_grade R f),LinearMap.comp_assoc]
  rw [R.twisting,LinearMap.add_comp,LinearMap.neg_comp,LinearMap.comp_assoc,
    q,P.strict_read,LinearMap.comp_assoc,P.twisting,LinearMap.comp_add,LinearMap.comp_neg,
    ← LinearMap.comp_assoc,← chain,quadratic_map,LinearMap.comp_assoc]

theorem strict_chain :
    (expand (strictEdge f P.r R.r)).comp P.differential =
      R.differential.comp (expand (strictEdge f P.r R.r)) := by
  symm
  apply (corestrict_defect_iff _ _ _ (P.strict_grade R f)
    (insertion_odd P.w P.raw) (insertion_odd R.w R.raw)).mp
  rw [defect,LinearMap.comp_sub,sub_eq_zero]
  apply LinearMap.ext
  intro z
  apply R.r.injective
  exact LinearMap.congr_fun (P.strict_twist R f) z

#print axioms strict_grade
#print axioms strict_read
#print axioms strict_twist
#print axioms strict_chain
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
