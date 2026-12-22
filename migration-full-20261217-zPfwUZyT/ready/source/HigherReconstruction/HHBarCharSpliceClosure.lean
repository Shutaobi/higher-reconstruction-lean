import HigherReconstruction.HHBarCharSpliceMonoEnds

/-! A pointwise signed cocycle on the two-object category restricts
to an honest Hochschild coderivation cycle on each colour. -/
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

def monochrome (k : Type*) [Field k] (i : Bool) (w : List A) : Prism.Path k A :=
  w.map fun a => (letter₀ k a,i)

theorem mono_tensor (k : Type*) [Field k] (i : Bool) (w : List A) :
    tensor (monochrome k i w) = word w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change tensor ((letter₀ k a,i)::monochrome k i w) = _
    rw [tensor_cons,ih,letter₀,letter_single,one_smul,←word_append]
    rfl

theorem mono_valid (k : Type*) [Field k] (i : Bool) (w : List A) :
    Prism.Mono i (monochrome k i w) := by
  intro a h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem mono_closed (W : Prism.Odd D) (F : Prism.Family k A) (i : Bool)
    (grade : ∀ js w, Grade g (degree g w+p) (F i js (word w)))
    (e : ∀ w, Prism.Mono i w →
      D.d (ev F i w) = koszulSign k (p+1) • inside W false i (ev F i) w +
      koszulSign k (p+1) • Prism.front D p F w - Prism.back D F i w) :
    ∃ z : D.bar.cycles p, symbol z = restrict F i := by
  apply cycle_of_defect
  · intro w; rw [restrict_word]; exact grade _ _
  apply ext_word
  intro v
  have hv := mono_valid k i v
  have u := e (monochrome k i v) hv
  rw [restrict_ev F i _ hv,mono_front D p F i _ hv,mono_back D F i _ hv,
    monochrome_inside W false i _ hv (ev F i) (restrict F i) (restrict_ev F i),
    if_neg (by decide),mono_tensor] at u
  rw [Ordered.defect_val,u,sub_self];rfl

theorem symbol_inj {z y : D.bar.cycles p} (h : symbol z = symbol y) : z = y := by
  apply Subtype.ext
  exact BarCoderivation.Relative.ext (show Form g p z.val from z.property.1).2
    (show Form g p y.val from y.property.1).2 rfl (signOp_one _ _) h

#print axioms mono_closed
#print axioms symbol_inj
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
