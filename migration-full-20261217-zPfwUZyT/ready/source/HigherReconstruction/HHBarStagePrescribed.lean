import HigherReconstruction.HHBarStageRebase

/-!
# §4: prescribed unary compatibility in the strict comparison

For a strict dg stage arrow F and a *given* candidate minimal-model
array f, the H⁰ coefficient condition is equivalent to agreement of
the two composites modulo actual degree-zero boundaries. This does
not assert that every A∞ map comes from a strict dg arrow, or that a
model comparison exists without the named minimal-model input.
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


include p₀ in
theorem truncπ_zero_edge {x : P.Trunc c} (hx : x ∈ P.truncW c 0) :
    P.truncπ h x = 0 ↔ ∃ z ∈ P.truncW c (-1), P.truncD c z = x := by
  have eq : P.truncπ h x = 0 ↔ P.cutMap h x = 0 := by
    change P.projectHZero (P.truncZero.symm (P.cutMap h x)) = 0 ↔ _
    constructor
    · intro e
      apply P.truncZero.symm.injective
      rw [map_zero]
      exact p₀.injective (e.trans (map_zero _).symm)
    · intro e
      rw [e,map_zero,map_zero]
  rw [eq]
  rcases lt_or_eq_of_le h with lt|rfl
  · exact P.cutMap_at lt hx
  · rw [cutMap_id]
    constructor
    · rintro rfl
      exact ⟨0,Submodule.zero_mem _,map_zero _⟩
    · rintro ⟨z,_,rfl⟩
      exact LinearMap.congr_fun P.truncD_zero z

include H in
theorem model_augmentation (x : Letters k I) :
    P.truncπ h (U x) = N.proj x := by
  obtain ⟨_,_,_,_,_,_,ha,_,hu,_⟩ := H
  rw [← hu,← AlgHom.toLinearMap_apply,← LinearMap.comp_apply,ha,Model.τ,
    LinearMap.comp_apply,← LinearMap.comp_apply corestrict letter,
    Model.corestrict_letter_id,LinearMap.id_apply]

include H in
theorem model_unary_grade {i : ℤ} {x : Letters k I} (hx : ∀ a ∈ x.support, N.g a = i) :
    U x ∈ P.truncW c (i+1) := by
  obtain ⟨_,_,_,hg,_,_,_,_,hu,_⟩ := H
  rw [← hu]
  let V := (P.truncW c (i+1)).comap T
  change (LinearMap.id : Words k I →ₗ[k] Words k I) (letter x) ∈ V
  apply map_mem_of_single
  intro a ha
  have e : degree N.g (FreeMonoid.toList a) = i :=
    (Finsupp.mem_supported k _).mp (letter_grade hx) ha
  change T (word (FreeMonoid.toList a)) ∈ P.truncW c (i+1)
  rw [← e]
  exact hg _

def AgreesAtZero (N : Model k I R) (U : Letters k I →ₗ[k] P.Trunc c)
    (U' : Letters k J →ₗ[k] P'.Trunc c) (f : List I → Letters k J) : Prop :=
  ∀ a, N.g a = -1 → ∃ z ∈ P'.truncW c (-1),
    P'.truncD c z = U' (f [a]) - F.alg (U (Finsupp.single a 1))

set_option maxHeartbeats 650000 in
include H H' in
theorem prescribed_iff (f : List I → Letters k J) (g : Graded N.g N'.g f) :
    AgreesAtZero F N U U' f ↔ Rebase.Realizes (F.stagePhi h h p₀ p₀' (hf 0)) N N' f := by
  unfold AgreesAtZero Rebase.Realizes
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have hx := model_unary_grade (P:=P) (N:=N) h H (i:=-1) (x:=Finsupp.single a 1)
    (fun b hb => (congrArg N.g ((Finsupp.mem_support_single b a (1:k)).mp hb).1).trans ha)
  have hy := model_unary_grade (P:=P') (N:=N') h H' (i:=-1) (x:=f [a])
    (fun b hb => (g [a] (by simp) b hb).trans (by simp [degree,ha]))
  rw [neg_add_cancel] at hx hy
  rw [← truncπ_zero_edge h p₀' (Submodule.sub_mem _ hy (F.grade hx)),
    map_sub,model_augmentation h H',← F.stagePhi_square h h p₀ p₀' (hf 0),
    model_augmentation h H,sub_eq_zero]

include H H' in
noncomputable def prescribedTransition (f : List I → Letters k J)
    (g : Graded N.g N'.g f) (s : Strict N.u N'.u f)
    (e : N'.b.comp (expand f) = (expand f).comp N.b)
    (a : AgreesAtZero F N U U' f) :
    Transition N (Rebase.model (F.stagePhi h h p₀ p₀' (hf 0)) N') where
  f := f
  grade := g
  strict := s
  id0 := (Rebase.realizes_iff _ f).mp ((prescribed_iff h F hf p₀ p₀' H H' f g).mp a)
  amap := e

#print axioms truncπ_zero_edge
#print axioms model_augmentation
#print axioms model_unary_grade
#print axioms prescribed_iff
#print axioms prescribedTransition
end HigherReconstruction.HHBarMap.DGSide


