import HigherReconstruction.PaperJoins.Sec025OriginalCOSHomCoordinates
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! A genuine positive Hom-tensor summand for ANY original finite path,
not just the names of its indices, and not a tensor over all untyped words.
Dropping the colour or changing a mixed row changes this linearly read summand. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular Characteristic.Unfold
open scoped Classical TensorProduct
variable {A O : Type}

abbrev ActualBarSlotLabel21 (H : Incidence A O) (g : A → ℤ) (a : A) :=
  {b : HomLabel H (H.source a) (H.target a) //
    labels H g (H.source a) (H.target a) b = (g a + 1) - 1}

def actualBarSlotTuple21 (H : Incidence A O) (g : A → ℤ) : A → List A → Type
  | a, [] => ActualBarSlotLabel21 H g a
  | a, b :: w => ActualBarSlotLabel21 H g a × actualBarSlotTuple21 H g b w

/-- Right association adds no scalar or empty factor: one letter is its own
true zeroCode Hom space. Basis labels themselves need not be finite. -/
def actualBarSlotTensor21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) :
    A → List A → ModuleCat.{0} k
  | a, [] => ModuleCat.of k ((zeroCode k (labels H g (H.source a) (H.target a))).X (g a+1))
  | a, b :: w => ModuleCat.of k
    ((zeroCode k (labels H g (H.source a) (H.target a))).X (g a+1) ⊗[k]
      ((actualBarSlotTensor21 k H g b w) : Type))

def actualBarSlotBasis21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) :
    (a : A) → (w : List A) → ((actualBarSlotTensor21 k H g a w) : Type) ≃ₗ[k]
      (actualBarSlotTuple21 H g a w →₀ k)
  | a, [] => originalCOSHomCoordinates21 k H g (H.source a) (H.target a) (g a+1)
  | a, b :: w => (TensorProduct.congr
      (originalCOSHomCoordinates21 k H g (H.source a) (H.target a) (g a+1))
      (actualBarSlotBasis21 k H g b w)).trans (_root_.finsuppTensorFinsupp' k _ _)

def actualBarTupleList21 (H : Incidence A O) (g : A → ℤ) :
    (a : A) → (w : List A) → actualBarSlotTuple21 H g a w → List A
  | _, [], x => [x.val.val]
  | _, b :: w, x => x.1.val.val :: actualBarTupleList21 H g b w x.2

private theorem tupleList_inj21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (a : A) (w : List A), Function.Injective (actualBarTupleList21 H g a w)
  | _, [] => by
    intro x y h
    exact Subtype.ext (Subtype.ext (List.cons.inj h).1)
  | _, b :: w => by
    intro x y h
    exact Prod.ext (Subtype.ext (Subtype.ext (List.cons.inj h).1))
      (tupleList_inj21 H g b w (List.cons.inj h).2)

private theorem tupleList_path21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (a : A) (w : List A) (i j : O), H.Path i j (a :: w) →
      ∀ x : actualBarSlotTuple21 H g a w,
        H.Path i j (actualBarTupleList21 H g a w x) ∧ actualBarTupleList21 H g a w x ≠ []
  | _, [], _, _, p, x => by
    cases p with
    | cons h₁ h₂ last =>
      cases last
      exact ⟨.cons (x.val.property.1.trans h₁) (x.val.property.2.trans h₂) (.nil _),
        List.cons_ne_nil _ _⟩
  | _, b :: w, _, _, p, x => by
    cases p with
    | cons h₁ h₂ tail =>
      exact ⟨.cons (x.1.val.property.1.trans h₁) (x.1.val.property.2.trans h₂)
          (tupleList_path21 H g b w _ _ tail x.2).1, List.cons_ne_nil _ _⟩

private def tupleMonomial21 (H : Incidence A O) (g : A → ℤ) (a : A) (w : List A)
    (v : actualBarSlotTuple21 H g a w) : FreeMonoid A :=
  FreeMonoid.ofList (actualBarTupleList21 H g a w v)

private theorem tupleMonomial_inj21 (H : Incidence A O) (g : A → ℤ) (a : A) (w : List A) :
    Function.Injective (tupleMonomial21 H g a w) := fun _ _ h =>
  tupleList_inj21 H g a w (congrArg FreeMonoid.toList h)

def actualHomTensorIntoNativeWords21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (a : A) (w : List A) : ((actualBarSlotTensor21 k H g a w) : Type) →ₗ[k] Words k A :=
  (Finsupp.lmapDomain k k (tupleMonomial21 H g a w)).comp
    (actualBarSlotBasis21 k H g a w).toLinearMap

def actualNativeWordsOntoHomTensor21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (a : A) (w : List A) : Words k A →ₗ[k] ((actualBarSlotTensor21 k H g a w) : Type) :=
  (actualBarSlotBasis21 k H g a w).symm.toLinearMap.comp
    (Finsupp.lcomapDomain (R:=k) (M:=k) _ (tupleMonomial_inj21 H g a w))

theorem actualHomTensorWords_retract21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (a : A) (w : List A) :
    Function.LeftInverse (actualNativeWordsOntoHomTensor21 k H g a w)
      (actualHomTensorIntoNativeWords21 k H g a w) := by
  intro v
  let M := tupleMonomial21 H g a w
  let e := actualBarSlotBasis21 k H g a w
  change e.symm (Finsupp.comapDomain M (Finsupp.mapDomain M (e v))
    (tupleMonomial_inj21 H g a w).injOn) = v
  exact (congrArg e.symm (Finsupp.comapDomain_mapDomain M (tupleMonomial_inj21 H g a w)
    (e v))).trans (e.symm_apply_apply v)

theorem actualHomTensorWords_typedSupport21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (a : A) (w : List A) {i j : O} (p : H.Path i j (a :: w))
    (v : (actualBarSlotTensor21 k H g a w : Type)) :
    ∀ z ∈ (actualHomTensorIntoNativeWords21 k H g a w v).support,
      H.Path i j (FreeMonoid.toList z) ∧ FreeMonoid.toList z ≠ [] := by
  classical
  intro z hz
  change z ∈ (Finsupp.mapDomain (tupleMonomial21 H g a w) (actualBarSlotBasis21 k H g a w v)).support at hz
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  exact tupleList_path21 H g a w i j p x

#print axioms actualBarSlotBasis21
#print axioms actualHomTensorWords_retract21
#print axioms actualHomTensorWords_typedSupport21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end