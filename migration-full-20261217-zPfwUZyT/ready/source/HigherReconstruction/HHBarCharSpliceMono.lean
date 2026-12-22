import HigherReconstruction.HHBarCharSpliceSystem
import HigherReconstruction.HHBarCharSymbols

/-! Recover the ordinary cochain on either monochromatic part.
Length matching includes the arity-zero term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism
variable {D : RawDG k g} {W : Prism.Odd D}
set_option maxHeartbeats 850000

def restrict (F : Prism.Family k A) (i : Bool) : Co k A :=
  Finsupp.linearCombination k fun w : FreeMonoid A =>
    F i (List.replicate (FreeMonoid.toList w).length i) (word (FreeMonoid.toList w))

theorem restrict_word (F : Prism.Family k A) (i : Bool) (w : List A) :
    restrict F i (word w) = F i (List.replicate w.length i) (word w) := by
  let u : FreeMonoid A → L k A := fun v =>
    F i (List.replicate (FreeMonoid.toList v).length i) (word (FreeMonoid.toList v))
  change (Finsupp.linearCombination k u) (Finsupp.single (FreeMonoid.ofList w) 1) =
    u (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=u) k 1 _).trans (one_smul _ _)

theorem mono_labels (i : Bool) (w : Prism.Path k A) (h : Prism.Mono i w) :
    labels w = List.replicate w.length i := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [show labels (x::w) = x.2::labels w by rfl,h _ List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),List.length_cons,List.replicate_succ]

theorem restrict_ev (F : Prism.Family k A) (i : Bool) (w : Prism.Path k A) (h : Prism.Mono i w) :
    ev F i w = restrict F i (tensor w) := by
  have ht : tensor w ∈ Supported k (fun u => u.length = w.length) :=
    product_length Prod.fst w
  let B := F i (labels w) - restrict F i
  have b : (letter.comp B) (tensor w) ∈ (⊥ : Submodule k (V k A)) := by
    apply map_mem_of_single
    intro j hj
    have he : (FreeMonoid.toList j).length = w.length := (Finsupp.mem_supported k _).mp ht hj
    change letter (B (word (FreeMonoid.toList j))) ∈ _
    rw [Submodule.mem_bot,show B = F i (labels w) - restrict F i from rfl,LinearMap.sub_apply,restrict_word,he,
      mono_labels i w h,sub_self,map_zero]
  rw [Submodule.mem_bot,LinearMap.comp_apply] at b
  have e := congrArg corestrict b
  rw [cogenerator,map_zero] at e
  exact sub_eq_zero.mp e

theorem cycle_of_defect {f : Co k A} (hf : Ordered.Weight g p f)
    (e : Ordered.defect D p f = 0) : ∃ z : D.bar.cycles p, symbol z = f := by
  obtain ⟨a,ha,h⟩ := Ordered.expand_symbol hf
  rw [← h,Ordered.defect_symbol D ha] at e
  have zero : Form g (p+1) (0 : Op k A) := (0 : D.bar.cycles (p+1)).property.1
  have q : D.bar.diff p a = 0 := BarCoderivation.Relative.ext
    (D.bar.diff_form ha).2 zero.2 rfl (signOp_one _ _) (by rw [e,LinearMap.comp_zero])
  exact ⟨⟨a,ha,q⟩,h⟩

#print axioms restrict_ev
#print axioms cycle_of_defect
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
