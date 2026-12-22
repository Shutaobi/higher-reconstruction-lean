import HigherReconstruction.HHBarStrictTotal
import HigherReconstruction.HHBarWindowModel

/-!
# §4: comparing a minimal model to a second dg stage

Composition with a strict stage quasi-isomorphism preserves all
Taylor clauses, including the chosen degree-zero augmentation. This
assertion does not assume that the dg stage map lifts to the full dg
algebras and does not invoke uniqueness of minimal models.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


open HigherReconstruction.HHPrimitive
variable {I J B B' : Type u} {N : Model k I R} {N' : Model k J R'}
  {E : Model k B R} {E' : Model k B' R'}
  (h : c ≤ 0)


theorem unary_then {d : X →ₗ[k] X} {e : Y →ₗ[k] Y} {l : S →ₗ[k] S}
    {u : X →ₗ[k] Y} {v : Y →ₗ[k] S}
    (hu : e.comp u = u.comp d) (hv : l.comp v = v.comp e)
    (huv : l.comp (v.comp u) = (v.comp u).comp d)
    (bu : Function.Bijective (Unary.onH hu))
    (bv : Function.Bijective (Unary.onH hv)) :
    Function.Bijective (Unary.onH huv) := by
  have e : Unary.onH huv = (Unary.onH hv).comp (Unary.onH hu) := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (Unary.boundaries d).mkQ_surjective x
    rfl
  rw [e]
  exact bv.comp bu

variable {L : Model k A' R} {D : DGSide L Q'}

theorem model_then
    (F : StrictDG (P.truncW c) (P.truncD c) (D.truncW c) (D.truncD c))
    (hf : F.QuasiIso)
    (square : ∀ x, D.truncπ h (F.alg x) = P.truncπ h x)
    {T : Words k I →ₗ[k] P.Trunc c} {U : Letters k I →ₗ[k] P.Trunc c}
    (H : P.IsTruncationModel h N T U) :
    D.IsTruncationModel h N (F.alg.toLinearMap.comp T) (F.alg.toLinearMap.comp U) := by
  obtain ⟨hm,hb,h0,hg,h1,hs,hπ,hq,hu,chain,qi⟩ := H
  have newChain : (D.truncD c).comp (F.alg.toLinearMap.comp U) =
      (F.alg.toLinearMap.comp U).comp N.d₁ := by
    rw [← LinearMap.comp_assoc,F.linear_chain,LinearMap.comp_assoc,chain,LinearMap.comp_assoc]
  refine ⟨hm,hb,?_,?_,?_,?_,?_,?_,?_,newChain,
    unary_then chain F.linear_chain newChain qi (F.total_stage hf)⟩
  · rw [LinearMap.comp_apply,h0,map_zero]
  · exact fun z => F.grade (hg z)
  · rw [LinearMap.comp_apply,h1,AlgHom.toLinearMap_apply,map_one]
  · intro z hz len
    rw [LinearMap.comp_apply,hs z hz len,map_zero]
  · have e : (D.truncπ h).toLinearMap.comp F.alg.toLinearMap = (P.truncπ h).toLinearMap :=
      LinearMap.ext square
    rw [← LinearMap.comp_assoc,e,hπ]
  · rw [LinearMap.comp_assoc,hq,LinearMap.comp_add,LinearMap.comp_neg,quadratic_map,
      ← LinearMap.comp_assoc,← F.linear_chain,LinearMap.comp_assoc]
  · intro x
    rw [LinearMap.comp_apply,hu,LinearMap.comp_apply]

#print axioms unary_then
#print axioms model_then
end HigherReconstruction.HHBarMap.DGSide


