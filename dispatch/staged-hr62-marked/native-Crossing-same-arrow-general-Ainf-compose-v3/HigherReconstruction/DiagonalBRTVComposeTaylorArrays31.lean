import HigherReconstruction.HHBarUnfoldDetect
import HigherReconstruction.HHPrimitiveBinary
import HigherReconstruction.HHPrimitiveWindowTop

/-! General A-infinity composition in the actual coaugmented tensor
model. No unit splitting, strictness, minimality, or isomorphism is
assumed for either arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
universe u v w w'
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {C : Type w'}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 125000

private theorem localExpandLetter31 {Y : Type*} {Z : Type*}
    (a : List Y → Letters k Z) (x : Letters k Y) :
    expand a (letter x) = letter (unary a x) := by
  have e : (expand a).comp letter = letter.comp (unary a) := by
    apply Finsupp.lhom_ext
    intro i c
    have t : unary a (Finsupp.single i c) = c • a [i] :=
      Finsupp.linearCombination_single k c i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,letter_single,map_smul,t,map_smul,expand_singleton]
  exact LinearMap.congr_fun e x

private theorem localCorestrictLetter31 {Z : Type*} (x : Letters k Z) :
    corestrict (letter x) = x := by
  have e : (corestrict (k:=k) (A:=Z)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply,letter_single,map_smul,corestrict_word,LinearMap.id_apply,
      Finsupp.smul_single',mul_one]
  exact LinearMap.congr_fun e x

private theorem localExpandOne31 {Y : Type*} {Z : Type*} (a : List Y → Letters k Z) :
    expand a (1 : Words k Y) = 1 := by
  simpa only [word_nil] using expand_empty a

def composeTaylorArrays31 (b : List B → Letters k C) (a : List A → Letters k B)
    (w : List A) : Letters k C :=
  corestrict (expand b (expand a (word w)))

theorem composeTaylorArrays_nil31
    (b : List B → Letters k C) (a : List A → Letters k B) :
    composeTaylorArrays31 b a [] = 0 := by
  change corestrict (expand b (expand a 1)) = 0
  rw [localExpandOne31 a,localExpandOne31 b]
  simpa only [word_nil] using (corestrict_word (k:=k) ([] : List C))

theorem composeTaylorArrays_expand31
    (b : List B → Letters k C) (a : List A → Letters k B) :
    expand (composeTaylorArrays31 b a) = (expand b).comp (expand a) := by
  have one : ((expand b).comp (expand a)) 1 = 1 := by
    rw [LinearMap.comp_apply,localExpandOne31 a,localExpandOne31 b]
  have ha : Coal (expand a) := expand_is_coalgebra a
  have hb : Coal (expand b) := expand_is_coalgebra b
  apply coal_eq (expand_is_coalgebra _) (ha.comp hb) (localExpandOne31 _) one
  intro w
  rw [← LinearMap.comp_apply,corestrict_expand,taylor_word]
  cases w with
  | nil => exact (composeTaylorArrays_nil31 b a).symm
  | cons i w => rfl

theorem composeTaylorArrays_unary31
    (b : List B → Letters k C) (a : List A → Letters k B) (x : Letters k A) :
    unary (composeTaylorArrays31 b a) x = unary b (unary a x) := by
  suffices e : letter (unary (composeTaylorArrays31 b a) x) = letter (unary b (unary a x)) by
    simpa only [localCorestrictLetter31] using (congrArg (corestrict (k:=k) (A:=C)) e)
  calc
    letter (unary (composeTaylorArrays31 b a) x) =
        expand (composeTaylorArrays31 b a) (letter x) :=
      (localExpandLetter31 (composeTaylorArrays31 b a) x).symm
    _ = expand b (expand a (letter x)) :=
      LinearMap.congr_fun (composeTaylorArrays_expand31 b a) (letter x)
    _ = letter (unary b (unary a x)) := by
      rw [localExpandLetter31 a x,localExpandLetter31 b (unary a x)]

theorem composeTaylorArrays_grade31
    {g : A → ℤ} {h : B → ℤ} {j : C → ℤ}
    {b : List B → Letters k C} {a : List A → Letters k B}
    (ga : Graded g h a) (gb : Graded h j b) :
    Graded g j (composeTaylorArrays31 b a) := by
  intro w _
  apply grade_core
  have q := expand_word_grade a g h ga w
  apply map_mem_of_single
  intro z hz
  have e : degree h (FreeMonoid.toList z) = degree g w :=
    (Finsupp.mem_supported k _).mp q hz
  rw [← e]
  exact expand_word_grade b h j gb (FreeMonoid.toList z)

theorem composeTaylorArrays_chain31
    {g : A → ℤ} {h : B → ℤ} {j : C → ℤ}
    {r : List A → Letters k A} {s : List B → Letters k B} {t : List C → Letters k C}
    {b : List B → Letters k C} {a : List A → Letters k B}
    (ea : (expand a).comp (insertionBar g r) = (insertionBar h s).comp (expand a))
    (eb : (expand b).comp (insertionBar h s) = (insertionBar j t).comp (expand b)) :
    (expand (composeTaylorArrays31 b a)).comp (insertionBar g r) =
      (insertionBar j t).comp (expand (composeTaylorArrays31 b a)) := by
  rw [composeTaylorArrays_expand31,LinearMap.comp_assoc,ea,← LinearMap.comp_assoc,eb,
    LinearMap.comp_assoc]

#print axioms composeTaylorArrays_nil31
#print axioms composeTaylorArrays_expand31
#print axioms composeTaylorArrays_unary31
#print axioms composeTaylorArrays_grade31
#print axioms composeTaylorArrays_chain31
end HigherReconstruction.Characteristic.Unfold
