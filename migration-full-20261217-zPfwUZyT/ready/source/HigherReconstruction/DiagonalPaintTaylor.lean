import HigherReconstruction.DiagonalPaintBasis

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

namespace Palette
variable (R : Palette B W t)

variable (c : Walk.Cycle B 0)

/-- Linear extension in the basis of all words, including arity zero. -/
def terms : Prism.Family k A := fun y js =>
  Finsupp.linearCombination k fun w : FreeMonoid A =>
    R.sample c y js (FreeMonoid.toList w)

theorem terms_word (y : Bool) (js : List Bool) (w : List A) :
    R.terms c y js (word w) = R.sample c y js w := by
  let b : FreeMonoid A → L k A := fun v => R.sample c y js (FreeMonoid.toList v)
  change (Finsupp.linearCombination k b) (Finsupp.single (FreeMonoid.ofList w) 1) =
    b (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=b) k 1 _).trans (one_smul _ _)

theorem terms_grade (y : Bool) (js : List Bool) {v : V k A}
    (h : v ∈ Homogeneous k g q) : Grade g (q+(-1)) (R.terms c y js v) := by
  have a : letter (R.terms c y js v) ∈ Homogeneous k g (q+(-1)) := by
    change (letter.comp (R.terms c y js)) v ∈ _
    apply map_mem_of_single
    intro i hi
    have e : degree g (FreeMonoid.toList i) = q := (Finsupp.mem_supported k _).mp h hi
    change letter (R.terms c y js (word (FreeMonoid.toList i))) ∈ _
    rw [R.terms_word,← e]
    exact letter_grade (R.sample_grade _ _ _ _)
  simpa only [cogenerator] using from_word a

theorem terms_pure (u : Walk B x y) (h : Pure (R.path u)) :
    ev (R.terms c) y (R.path u) = R.value c u := by
  obtain ⟨w,e,f,d⟩ := R.decompose u h
  rw [ev,f,R.terms_word,R.sample_eq _ u h _ e d]

#print axioms terms_grade
#print axioms terms_pure
end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
