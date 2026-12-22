import HigherReconstruction.HHBarLiftConstruct
import HigherReconstruction.HHRebaseArrow
import HigherReconstruction.HHPrimitiveInverse
import HigherReconstruction.HHPrimitiveBinary

/-!
# §4: comparison of two chosen minimal models of good truncations

A strict dg algebra map F induces a strictly unital A∞ comparison a of
the chosen minimal stage models. We exhibit a normalized degree-zero H
satisfying the signed gauge equation, not only a square on cohomology.
If F is a quasi-isomorphism we exhibit a two-sided inverse A∞ array
and prove that the specified H⁰ map is exactly the one induced by F.
-/
noncomputable section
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


variable (F : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c) (P'.truncD c))
  (hf : F.QuasiIso) (p₀ : Function.Bijective P.projectHZero)
  (p₀' : Function.Bijective P'.projectHZero)

variable {T : Words k I →ₗ[k] P.Trunc c} {U : Letters k I →ₗ[k] P.Trunc c}
  {T' : Words k J →ₗ[k] P'.Trunc c} {U' : Letters k J →ₗ[k] P'.Trunc c}
  (H : P.IsTruncationModel h N T U) (H' : P'.IsTruncationModel h N' T' U')


open Lift

def GaugeSquare (N : Model k I R) (T : Words k I →ₗ[k] P.Trunc c)
    (T' : Words k J →ₗ[k] P'.Trunc c) (f : List I → Letters k J) : Prop :=
  ∃ H : Words k I →ₗ[k] P'.Trunc c, H (word []) = 0 ∧
    Lift.Pure P' c N.g 0 H ∧ Lift.Kills N.u H ∧
    Lift.residual N (P'.truncD c) (F.alg.toLinearMap.comp T) (T'.comp (expand f)) H = 0

include H in
theorem push_twist : Lift.Twisting P' c N (F.alg.toLinearMap.comp T) := by
  have a := Lift.target_twist H
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [LinearMap.comp_apply,a.un.nil,map_zero]
  · rw [LinearMap.comp_apply,a.un.unit,AlgHom.toLinearMap_apply,map_one]
  · intro w hw len
    rw [LinearMap.comp_apply,a.un.higher w hw len,map_zero]
  · exact fun w => F.grade (a.gr w)
  · rw [LinearMap.comp_assoc,a.mc,LinearMap.comp_add,LinearMap.comp_neg,quadratic_map,
      ← LinearMap.comp_assoc,← F.linear_chain,LinearMap.comp_assoc]

include H H' in
theorem stage_comparison :
    ∃ a : Rebase.Arrow N N', a.f [] = 0 ∧
      AgreesUnary F U U' a.f ∧ GaugeSquare F N T T' a.f := by
  have ta := push_twist h F H
  have m : N.d₁ = 0 := H.1
  obtain ⟨b,v⟩ := Lift.Candidate.construct m ta H'
  let a : Rebase.Arrow N N' := ⟨b.f,b.g,b.u,b.chain m ta H' v⟩
  refine ⟨a,b.z,?_,b.H,b.zh,b.gh,b.kh,v⟩
  intro i
  have e := b.first m ta H' v i
  have u : T (word [i]) = U (Finsupp.single i 1) := by
    have s := H.2.2.2.2.2.2.2.2.1 (Finsupp.single i 1)
    rwa [letter_single,one_smul] at s
  rw [LinearMap.comp_apply,u] at e
  exact ⟨_,e⟩

set_option maxHeartbeats 800000 in
theorem stage_iso :
    ∃ a : Rebase.Iso (F.stagePhi h h p₀ p₀' (hf 0)) N N',
      unary a.f = (canonicalUnary h F hf p₀ p₀' H H').toLinearMap ∧
      GaugeSquare F N T T' a.f := by
  obtain ⟨a,z,ag,sq⟩ := stage_comparison h F H H'
  obtain ⟨bi,hp⟩ := strict_unary_comparison h F hf p₀ p₀' H H' a.f ag
  let φ := F.stagePhi h h p₀ p₀' (hf 0)
  let t := a.common φ hp
  obtain ⟨g,e,i,j⟩ := HHPrimitive.Coal.inverse_transition t z bi
  exact ⟨⟨a.f,g.f,z,e,a.grade,g.grade,a.strict,g.strict,a.commute,g.amap,i,j,hp⟩,
    (agreesUnary_iff h F hf p₀ p₀' H H' a.f).mp ag,sq⟩

theorem canonicalUnary_binary (x y : Letters k I) :
    canonicalUnary h F hf p₀ p₀' H H' (targetPair N.g N.m x y) =
      targetPair N'.g N'.m (canonicalUnary h F hf p₀ p₀' H H' x)
        (canonicalUnary h F hf p₀ p₀' H H' y) := by
  obtain ⟨a,e,_⟩ := stage_iso h F hf p₀ p₀' H H'
  have eq := unary_product (minimal_letters N H.1) (minimal_letters N' H'.1) a.gr a.comm x y
  rw [e] at eq
  exact eq

#print axioms stage_comparison
#print axioms stage_iso
#print axioms canonicalUnary_binary
end HigherReconstruction.HHBarMap.DGSide

