import HigherReconstruction.HHSharpWords
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Split a nonempty word at its first letter

The actual augmentation ideal is identified with the free *right*
module. The empty word is handled separately in join_split.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

namespace TensorWords
variable (k I)

def join : (I →₀ Words k I) →ₗ[k] Words k I :=
  Finsupp.lsum k fun i => LinearMap.mul k _ (word [i])

def take : List I → (I →₀ Words k I)
  | [] => 0
  | i::l => Finsupp.single i (word l)

def split : Words k I →ₗ[k] (I →₀ Words k I) :=
  Finsupp.linearCombination k fun i => take k I (FreeMonoid.toList i)

theorem join_single (i : I) (x : Words k I) :
    join k I (Finsupp.single i x) = word [i] * x := by
  rw [join,Finsupp.lsum_single]
  rfl

theorem split_word (w : List I) : split k I (word w) = take k I w := by
  let v := fun i : FreeMonoid I => take k I (FreeMonoid.toList i)
  exact (Finsupp.linearCombination_single (v:=v) k 1 (FreeMonoid.ofList w)).trans
    (one_smul k _)

theorem split_join (x : I →₀ Words k I) : split k I (join k I x) = x := by
  have e : (split k I).comp (join k I) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i z
    have h : (split k I).comp (LinearMap.mul k _ (word [i])) = Finsupp.lsingle i := by
      apply ext_word
      intro w
      change split k I (word [i] * word w) = Finsupp.single i (word w)
      rw [← word_append,split_word]
      rfl
    rw [LinearMap.comp_apply,join_single]
    exact LinearMap.congr_fun h z
  exact LinearMap.congr_fun e x

theorem join_split (x : Words k I) :
    join k I (split k I x) + aug k I x • (1:Words k I) = x := by
  have e : (join k I).comp (split k I) + (aug k I).toLinearMap.smulRight 1 = LinearMap.id := by
    apply ext_word
    intro l
    rw [LinearMap.add_apply,LinearMap.comp_apply,split_word,LinearMap.smulRight_apply,
      AlgHom.toLinearMap_apply,LinearMap.id_apply]
    cases l with
    | nil => rw [take,map_zero,word_nil,map_one,one_smul,zero_add]
    | cons i l => rw [take,join_single,← word_append,aug_cons,zero_smul,add_zero];rfl
  exact LinearMap.congr_fun e x

theorem aug_join (x : I →₀ Words k I) : aug k I (join k I x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,zero_add]
  | single i z => rw [join_single,map_mul,aug_cons,zero_mul]

theorem join_right (x : I →₀ Words k I) (a : Words k I) :
    join k I ((Free.right k (Words k I) _).act a x) = join k I x * a := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,map_add,add_mul,h,g]
  | single i z => rw [Free.right_single,join_single,join_single,mul_assoc]

def idealEquiv : (I →₀ Words k I) ≃ₗ[k] LinearMap.ker (aug k I).toLinearMap :=
  LinearEquiv.ofBijective ((join k I).codRestrict _ (aug_join k I)) (by
    constructor
    · intro x y e
      exact (split_join k I x).symm.trans ((congrArg (split k I) (congrArg
        (fun z : LinearMap.ker (aug k I).toLinearMap => z.val) e)).trans (split_join k I y))
    · intro y
      refine ⟨split k I y.val,Subtype.ext ?_⟩
      have e := join_split k I y.val
      rw [show aug k I y.val = 0 from y.property,zero_smul,add_zero] at e
      exact e)

open scoped Classical

def tensorIdeal :
    (Letters k I ⊗[k] Words k I) ≃ₗ[k] LinearMap.ker (aug k I).toLinearMap :=
  (TensorProduct.equivFinsuppOfBasisLeft (Finsupp.basisSingleOne (R:=k) (ι:=I))).trans
    (idealEquiv k I)

theorem tensorIdeal_apply (a : I) (x : Words k I) :
    (tensorIdeal k I (Finsupp.single a 1 ⊗ₜ[k] x)).val = word [a] * x := by
  let D := Finsupp.basisSingleOne (R:=k) (ι:=I)
  have e : TensorProduct.equivFinsuppOfBasisLeft D (Finsupp.single a 1 ⊗ₜ[k] x) =
      Finsupp.single a x := by
    change TensorProduct.equivFinsuppOfBasisLeft D (D a ⊗ₜ[k] x) = _
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul,D.repr_self,
      Finsupp.mapRange_single,one_smul]
  change join k I (TensorProduct.equivFinsuppOfBasisLeft D _) = _
  rw [e,join_single]

end TensorWords

end HigherReconstruction.HHSharp
