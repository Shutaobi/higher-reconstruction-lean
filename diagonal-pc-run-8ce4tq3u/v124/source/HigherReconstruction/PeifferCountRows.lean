import HigherReconstruction.PeifferCountSeries
import HigherReconstruction.BarVariation
/-! # Scalar change on algebraic finite words.
No assumption on boundedness of the grading or on dimension is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {A : Type w}
set_option maxHeartbeats 500000
set_option maxRecDepth 2800

variable (ι : k →+* K)
def rowChange (A : Type*) : Letters k A →+ Letters K A where
  toFun := Finsupp.mapRange ι (map_zero _)
  map_zero' := Finsupp.ext fun _ => map_zero ι
  map_add' x y := Finsupp.ext fun i => map_add ι (x i) (y i)

theorem row_single (i : A) (a : k) :
    rowChange ι A (Finsupp.single i a) = Finsupp.single i (ι a) := Finsupp.mapRange_single (hf := map_zero ι)

theorem row_support (x : Letters k A) :
    (rowChange ι A x).support = x.support :=
  Finsupp.support_mapRange_of_injective (map_zero ι) x ι.injective

theorem row_inj : Function.Injective (rowChange ι A) :=
  fun _ _ h => Finsupp.ext fun i => ι.injective (DFunLike.congr_fun h i)

theorem comb_change {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module K Y]
    (F : X →+ Y) (sc : ∀ (a:k) x, F (a • x) = ι a • F x)
    (f : Letters k A →ₗ[k] X) (g : Letters K A →ₗ[K] Y)
    (h : ∀ i, F (f (Finsupp.single i 1)) = g (Finsupp.single i 1)) (x : Letters k A) :
    F (f x) = g (rowChange ι A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single i a =>
    have hs (r : k) : Finsupp.single i r = r • Finsupp.single i (1:k) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [row_single,hs a,map_smul,sc,h,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]

def wordChange (A : Type*) : Words k A →+* Words K A :=
  MonoidAlgebra.mapRangeRingHom (FreeMonoid A) ι

theorem wordChange_row (x : Words k A) :
    wordChange ι A x = rowChange ι (FreeMonoid A) x := by
  apply Finsupp.ext
  intro i
  rw [wordChange,MonoidAlgebra.mapRangeRingHom_apply]
  rfl

theorem word_inj : Function.Injective (wordChange ι A) := by
  intro x y h
  rw [wordChange_row,wordChange_row] at h
  exact row_inj ι h

theorem word_smul (a : k) (x : Words k A) :
    wordChange ι A (a • x) = ι a • wordChange ι A x := by
  rw [wordChange_row,wordChange_row]
  exact Finsupp.ext fun i => map_mul ι a (x i)

theorem word_base (w : List A) : wordChange ι A (word w) = word w := by
  rw [wordChange_row]
  change rowChange ι _ (Finsupp.single _ 1) = _
  rw [row_single,map_one]
  rfl

theorem word_letter (x : Letters k A) :
    wordChange ι A (letter x) = letter (rowChange ι A x) := by
  refine comb_change ι (wordChange ι A).toAddMonoidHom (word_smul ι) letter letter ?_ x
  intro i
  simp only [letter_single,one_smul]
  exact word_base ι _

theorem sign_change (n : ℤ) : ι (koszulSign k n) = koszulSign K n := by
  unfold koszulSign
  split <;> simp

#print axioms word_letter
#print axioms comb_change

end HigherReconstruction.ContactDescent.Small

