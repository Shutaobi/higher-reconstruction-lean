import HigherReconstruction.HHBCNativePhase
import HigherReconstruction.HHBCAnchorRead
import HigherReconstruction.LFSigns
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open COS HHBarMap.DGSide
open BarTriangular BarCoderivation BarVariation BarMarked HHBarMap
universe u
variable {k : Type u} [Field k] {X : Live k} (P : Coordinates X) (R : Frame X)
set_option maxHeartbeats 1000000

theorem Coordinates.phase_chain_back :
    (expand P.phaseArrow).comp P.differential =
      (insertionBar P.w P.plus).comp (expand P.phaseArrow) := by
  let G := expand P.phaseArrow
  have inv : G.comp G = LinearMap.id := by
    change (expand P.phaseArrow).comp (expand P.phaseArrow) = _
    unfold Coordinates.phaseArrow
    rw [Characteristic.K.HExt.Unary.Taylor.diagonal_expand]
    have h : P.phaseLin.comp P.phaseLin = LinearMap.id := LinearMap.ext P.phaseIso.left_inv
    change ((diagonal P.phaseLin).comp (diagonal P.phaseLin)).toLinearMap = _
    rw [diagonal_comp,h,diagonal_id]
    rfl
  have c : G.comp (insertionBar P.w P.plus) = P.differential.comp G := P.phase_chain
  change G.comp P.differential = (insertionBar P.w P.plus).comp G
  have ii (x : Words k P.I) : G (G x) = x := LinearMap.congr_fun inv x
  apply LinearMap.ext
  intro x
  have step := congrArg G (LinearMap.congr_fun c (G x))
  change G (G (insertionBar P.w P.plus (G x))) = G (P.differential (G (G x))) at step
  rw [ii,ii] at step
  exact step.symm

structure PlusDown where
  f : List P.I → Letters k R.I
  strict : Strict P.u R.unit f
  grade : Graded P.w R.wt f
  chain : (expand f).comp (insertionBar P.w P.plus) = R.d.comp (expand f)
  read : ∀ n (z : Cy X n), unary f (P.r.symm z.val) =
      R.mark.symm (DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z))

def PlusDown.asDown (D : PlusDown P R) : Down P R.conjugate where
  f := through P.phaseArrow D.f
  strict := Anchor.strict _ _ P.phase_strict D.strict
  grade := by
    apply word_read_grade
    intro i
    change (BarTriangular.project R.wt i).comp (expand (through P.phaseArrow D.f)) =
      (expand (through P.phaseArrow D.f)).comp (BarTriangular.project P.w i)
    rw [Anchor.bar,← LinearMap.comp_assoc,
      expand_commutes_project D.f P.w R.wt D.grade,LinearMap.comp_assoc,
      expand_commutes_project P.phaseArrow P.w P.w P.phase_graded,LinearMap.comp_assoc]
  chain := Anchor.chain _ _ _ _ _ (P.phase_chain_back) D.chain
  read n z := by
    rw [Anchor.first,P.phase_unary]
    change ((unary D.f).comp P.phaseLin) (P.r.symm z.val) = _
    rw [P.reverse_read_native R (unary D.f) D.read]
    change _ = R.mark.symm ((Frame.signH X).symm
      (DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z)))
    rw [Frame.signH_inverse,Frame.signH_single]
    rfl

#print axioms Coordinates.phase_chain_back
#print axioms PlusDown.asDown
end HigherReconstruction.HHPrimitive.Anchor.Local
end
