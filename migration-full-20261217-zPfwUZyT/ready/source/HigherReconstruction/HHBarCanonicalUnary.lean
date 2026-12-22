import HigherReconstruction.HHBarStageUnary

/-!
# §4: the canonical unary isomorphism between the minimal truncation models

Kadeishvili comparison must produce higher Taylor coefficients. Its unary
term, in contrast, is already unique: it is the unique representative in the
second minimal model of the class identified by the strict stage morphism.
The construction uses actual classes of cycles rather than a choice of lifts.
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


section Align
variable (d : S →ₗ[k] S) (u : X →ₗ[k] S) (v : Y →ₗ[k] S)
  (cu : ∀ x, d (u x) = 0) (cv : ∀ y, d (v y) = 0)
  (qu : Quasi 0 d u) (qv : Quasi 0 d v)

def classMap : X →ₗ[k] Unary.H d :=
  (Unary.boundaries d).mkQ.comp (u.codRestrict (LinearMap.ker d) cu)

include qu in
theorem classMap_bijective : Function.Bijective (classMap d u cu) := by
  obtain ⟨hi,hs⟩ := (Unary.minimal_iff rfl).mp qu
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [classMap,LinearMap.comp_apply,Unary.mk_zero] at hx
    obtain ⟨y,hy⟩ := hx
    exact hi x y hy
  · intro w
    induction w using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨x,y,e⟩ := hs z.val z.property
      refine ⟨x,?_⟩
      change (Unary.boundaries d).mkQ _ = (Unary.boundaries d).mkQ z
      rw [eq_comm,← sub_eq_zero,← map_sub,Unary.mk_zero]
      exact ⟨y,by change z.val-u x = d y; rw [← e]; abel⟩

theorem classMap_eq (x : X) (y : Y) : classMap d v cv y = classMap d u cu x ↔
    ∃ z, d z = v y - u x := by
  rw [classMap,classMap,LinearMap.comp_apply,LinearMap.comp_apply,← sub_eq_zero,
    ← map_sub,Unary.mk_zero]
  exact exists_congr fun _ => eq_comm

def alignUnary : X ≃ₗ[k] Y :=
  (LinearEquiv.ofBijective _ (classMap_bijective d u cu qu)).trans
    (LinearEquiv.ofBijective _ (classMap_bijective d v cv qv)).symm

theorem alignUnary_iff (x : X) (y : Y) : y = alignUnary d u v cu cv qu qv x ↔
    ∃ z, d z = v y - u x := by
  rw [← classMap_eq d u v cu cv x y]
  let V := LinearEquiv.ofBijective _ (classMap_bijective d v cv qv)
  change y = V.symm (classMap d u cu x) ↔ V y = classMap d u cu x
  rw [← V.injective.eq_iff,V.apply_symm_apply]

end Align

def canonicalUnary : Letters k I ≃ₗ[k] Letters k J := by
  have l := rebase_model_then h F hf p₀ p₀' H
  have ql := model_quasi h l
  have cl := model_closed h l
  exact alignUnary (P'.truncD c) (F.alg.toLinearMap.comp U) U' cl (model_closed h H')
    ql (model_quasi h H')

theorem canonicalUnary_iff (x : Letters k I) (y : Letters k J) :
    y = canonicalUnary h F hf p₀ p₀' H H' x ↔ ∃ z, P'.truncD c z = U' y - F.alg (U x) := by
  unfold canonicalUnary
  exact alignUnary_iff _ _ _ _ _ _ _ _ _

theorem agreesUnary_iff (f : List I → Letters k J) :
    AgreesUnary F U U' f ↔ unary f = (canonicalUnary h F hf p₀ p₀' H H').toLinearMap := by
  constructor
  · intro a
    apply ext_letter
    intro i
    rw [unary_single,LinearEquiv.coe_coe,canonicalUnary_iff]
    exact a i
  · intro e i
    apply (canonicalUnary_iff h F hf p₀ p₀' H H' (Finsupp.single i 1) _).mp
    rw [← unary_single f i,e]
    rfl

#print axioms alignUnary_iff
#print axioms canonicalUnary
#print axioms agreesUnary_iff
end HigherReconstruction.HHBarMap.DGSide

