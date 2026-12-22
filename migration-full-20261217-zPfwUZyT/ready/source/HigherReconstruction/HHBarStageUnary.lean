import HigherReconstruction.HHBarStageReduction

/-!
# §4: a comparison over the strict stage forces unary bijectivity

It suffices to know agreement of the two unary composites modulo actual
boundaries on letters. No inverse array, bijectivity hypothesis on f₁,
or separately specified identification of H⁰ is used here.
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


variable (F : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c) (P'.truncD c))
  (hf : F.QuasiIso) (p₀ : Function.Bijective P.projectHZero)
  (p₀' : Function.Bijective P'.projectHZero)

variable {T : Words k I →ₗ[k] P.Trunc c} {U : Letters k I →ₗ[k] P.Trunc c}
  {T' : Words k J →ₗ[k] P'.Trunc c} {U' : Letters k J →ₗ[k] P'.Trunc c}
  (H : P.IsTruncationModel h N T U) (H' : P'.IsTruncationModel h N' T' U')


def AgreesUnary (U : Letters k I →ₗ[k] P.Trunc c)
    (U' : Letters k J →ₗ[k] P'.Trunc c) (f : List I → Letters k J) : Prop :=
  ∀ a, ∃ z, P'.truncD c z = U' (f [a]) - F.alg (U (Finsupp.single a 1))

theorem agreesUnary_all (f : List I → Letters k J) (a : AgreesUnary F U U' f)
    (x : Letters k I) :
    ∃ z, P'.truncD c z = U' (unary f x) - F.alg (U x) := by
  let J₀ := LinearMap.range (P'.truncD c)
  let D := U'.comp (unary f) - F.alg.toLinearMap.comp U
  have eq : J₀.mkQ.comp D = 0 := by
    apply ext_letter
    intro i
    rw [LinearMap.comp_apply,LinearMap.zero_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change ∃ z, P'.truncD c z = U' (unary f (Finsupp.single i 1)) - F.alg (U (Finsupp.single i 1))
    rw [unary_single]
    exact a i
  have e := LinearMap.congr_fun eq x
  rw [LinearMap.comp_apply,LinearMap.zero_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at e
  exact e

include H in
theorem model_quasi : Quasi 0 (P.truncD c) U := by
  obtain ⟨hm,_,_,_,_,_,_,_,_,chain,qi⟩ := H
  have e := (Unary.bijective_iff chain).mp qi
  rwa [hm] at e

include H in
theorem model_closed (x : Letters k I) : P.truncD c (U x) = 0 := by
  obtain ⟨hm,_,_,_,_,_,_,_,_,chain,_⟩ := H
  rw [← LinearMap.comp_apply,chain,hm,LinearMap.comp_zero,LinearMap.zero_apply]

theorem compare_minimal (d : S →ₗ[k] S) (u : X →ₗ[k] S) (v : Y →ₗ[k] S) (j : X →ₗ[k] Y)
    (qu : Quasi 0 d u) (qv : Quasi 0 d v) (cv : ∀ y, d (v y) = 0)
    (ag : ∀ x, ∃ a, d a = v (j x) - u x) : Function.Bijective j := by
  have hu := (Unary.minimal_iff rfl).mp qu
  have hv := (Unary.minimal_iff rfl).mp qv
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := ag x
    rw [hx,map_zero,zero_sub] at ha
    exact hu.1 x (-a) (by rw [map_neg,ha,neg_neg])
  · intro y
    obtain ⟨x,z,e⟩ := hu.2 (v y) (cv y)
    obtain ⟨a,ha⟩ := ag x
    refine ⟨x,sub_eq_zero.mp (hv.1 (j x - y) (a-z) ?_)⟩
    rw [map_sub,map_sub,ha,← e]
    abel

set_option maxHeartbeats 650000 in
include H H' in
theorem strict_unary_comparison (f : List I → Letters k J) (a : AgreesUnary F U U' f) :
    Function.Bijective (unary f) ∧ Rebase.Realizes (F.stagePhi h h p₀ p₀' (hf 0)) N N' f := by
  have l := rebase_model_then h F hf p₀ p₀' H
  have ql := model_quasi h l
  constructor
  · exact compare_minimal (P'.truncD c) (F.alg.toLinearMap.comp U) U' (unary f)
      ql (model_quasi h H') (model_closed h H') (agreesUnary_all F f a)
  · intro i _
    obtain ⟨z,e⟩ := a i
    have eq := congrArg (P'.truncπ h) e
    rw [truncπ_d,map_sub,model_augmentation h H',← F.stagePhi_square h h p₀ p₀' (hf 0),
      model_augmentation h H] at eq
    exact sub_eq_zero.mp eq.symm

#print axioms agreesUnary_all
#print axioms compare_minimal
#print axioms strict_unary_comparison
end HigherReconstruction.HHBarMap.DGSide


