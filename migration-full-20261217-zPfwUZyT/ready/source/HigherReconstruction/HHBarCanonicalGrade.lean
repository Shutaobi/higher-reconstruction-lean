import HigherReconstruction.HHBarCanonicalUnary

/-!
# §4: homogeneous, unital, labelled and functorial canonical comparison

Comparing two minimal models through the same target cohomology gives
the only possible unary Taylor coefficient. It preserves suspended degrees
and units; witnesses for the comparison square may be taken one actual
chain degree lower, including at the bottom.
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


include H in
theorem model_unary_unit : U (Finsupp.single N.u 1) = 1 := by
  obtain ⟨_,_,_,_,one,_,_,_,hu,_⟩ := H
  rw [← hu,letter_single,one_smul,one]

include H in
theorem model_part [DirectSum.Decomposition (P.truncW c)] (i : ℤ) (x : Letters k I) :
    U (Word.weight k N.g i x) = At.part (P.truncW c) (i+1) (U x) := by
  have e : U.comp (Word.weight k N.g i) = (At.part (P.truncW c) (i+1)).comp U := by
    apply ext_letter
    intro a
    have hx := model_unary_grade (P:=P) (N:=N) h H (i:=N.g a) (x:=Finsupp.single a 1)
      (fun b hb => congrArg N.g ((Finsupp.mem_support_single b a (1:k)).mp hb).1)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Word.weight_single]
    split
    · rename_i e
      rw [← e,At.part_hit _ hx]
    · rw [map_zero,At.part_miss _ hx (by omega)]
  exact LinearMap.congr_fun e x

theorem canonicalUnary_boundary (x : Letters k I) :
    ∃ z, P'.truncD c z = U' (canonicalUnary h F hf p₀ p₀' H H' x) - F.alg (U x) :=
  (canonicalUnary_iff h F hf p₀ p₀' H H' x _).mp rfl

theorem canonicalUnary_unit :
    canonicalUnary h F hf p₀ p₀' H H' (Finsupp.single N.u 1) = Finsupp.single N'.u 1 := by
  rw [eq_comm,canonicalUnary_iff]
  exact ⟨0,by rw [map_zero,model_unary_unit h H,model_unary_unit h H',map_one,sub_self]⟩

theorem canonicalUnary_proj (x : Letters k I) :
    N'.proj (canonicalUnary h F hf p₀ p₀' H H' x) =
      F.stagePhi h h p₀ p₀' (hf 0) (N.proj x) := by
  obtain ⟨z,e⟩ := canonicalUnary_boundary h F hf p₀ p₀' H H' x
  have eq := congrArg (P'.truncπ h) e
  rw [truncπ_d,map_sub,model_augmentation h H',← F.stagePhi_square h h p₀ p₀' (hf 0),
    model_augmentation h H] at eq
  exact sub_eq_zero.mp eq.symm

theorem canonicalUnary_weight {i : ℤ} {x : Letters k I} (hx : ∀ a ∈ x.support, N.g a = i) :
    Word.weight k N'.g i (canonicalUnary h F hf p₀ p₀' H H' x) =
      canonicalUnary h F hf p₀ p₀' H H' x := by
  letI := (P'.trunc_internal c).chooseDecomposition
  have hx' := F.grade (model_unary_grade h H hx)
  obtain ⟨z,e⟩ := canonicalUnary_boundary h F hf p₀ p₀' H H' x
  apply (canonicalUnary_iff h F hf p₀ p₀' H H' x _).mpr
  refine ⟨At.part (P'.truncW c) (i+1-1) z,?_⟩
  rw [At.part_d _ _ (fun _ _ g => P'.trunc_grade c g),e,map_sub,At.part_hit _ hx',
    model_part h H']

theorem canonicalUnary_grade {i : ℤ} {x : Letters k I} (hx : ∀ a ∈ x.support, N.g a = i) :
    ∀ b ∈ (canonicalUnary h F hf p₀ p₀' H H' x).support, N'.g b = i := by
  intro b hb
  by_contra ne
  have eq := DFunLike.congr_fun (canonicalUnary_weight h F hf p₀ p₀' H H' hx) b
  rw [Word.weight_val,if_neg ne] at eq
  exact (Finsupp.mem_support_iff.mp hb) eq.symm

theorem canonicalUnary_homogeneous_boundary {i : ℤ} {x : Letters k I}
    (hx : ∀ a ∈ x.support, N.g a = i) :
    ∃ z ∈ P'.truncW c i, P'.truncD c z =
      U' (canonicalUnary h F hf p₀ p₀' H H' x) - F.alg (U x) := by
  letI := (P'.trunc_internal c).chooseDecomposition
  have hy := model_unary_grade h H' (canonicalUnary_grade h F hf p₀ p₀' H H' hx)
  have hx' := F.grade (model_unary_grade h H hx)
  obtain ⟨z,e⟩ := canonicalUnary_boundary h F hf p₀ p₀' H H' x
  refine ⟨At.part (P'.truncW c) (i+1-1) z,by rw [Int.add_sub_cancel]; exact At.part_mem _ _ _,?_⟩
  rw [At.part_d _ _ (fun _ _ g => P'.trunc_grade c g),e,map_sub,At.part_hit _ hx',At.part_hit _ hy]

#print axioms canonicalUnary_unit
#print axioms canonicalUnary_proj
#print axioms canonicalUnary_grade
#print axioms canonicalUnary_homogeneous_boundary
end HigherReconstruction.HHBarMap.DGSide

