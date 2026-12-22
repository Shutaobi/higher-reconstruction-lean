import HigherReconstruction.HHBarCharSpliceRecover

/-!
§2.4 (TeX 786–811, 826–833). Specialize every mixed path, not only
the two monochrome restrictions. Polynomial degrees may grow with the
word. A Family has slots for invalid arities; those are projected to
zero here, and product_length proves this leaves every legal path intact.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
namespace MixedSpecialization
open Prism Splice K.Polys
variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
variable {D : RawDG k g} {W : Prism.Odd D}
set_option maxHeartbeats 900000

theorem realize (k : Type*) [Field k] (js : List Bool) (w : List A)
    (h : w.length = js.length) :
    ∃ c : Prism.Path k A, labels c = js ∧ tensor c = word w := by
  induction w generalizing js with
  | nil =>
    cases js with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons j js => simp at h
  | cons a w ih =>
    cases js with
    | nil => simp at h
    | cons j js =>
      obtain ⟨c,hc,ec⟩ := ih js (Nat.succ.inj h)
      refine ⟨(letter₀ k a,j)::c,?_,?_⟩
      · change j::labels c = j::js
        rw [hc]
      · rw [tensor_cons,ec,letter₀,letter_single,one_smul,←word_append]
        rfl

variable (z : Prism.Relative W p)

theorem finite_word (i : Bool) (js : List Bool) (w : List A)
    (h : w.length = js.length) :
    ∃ N, ∀ r ≥ N, z.co r i js (word w) = 0 := by
  obtain ⟨c,hc,ec⟩ := realize k js w h
  obtain ⟨N,u⟩ := z.finite i c
  exact ⟨N,fun r hr => by simpa only [ev,hc,ec] using u r hr⟩

def row (i : Bool) (js : List Bool) (w : List A) : PolynomialModule k (L k A) :=
  if h : w.length = js.length then
    Finsupp.onFinset (Finset.range (finite_word z i js w h).choose)
      (fun r => z.co r i js (word w)) (by
        intro r hr
        exact Finset.mem_range.mpr (lt_of_not_ge fun e =>
          hr ((finite_word z i js w h).choose_spec r e)))
  else 0

theorem row_apply (i : Bool) (js : List Bool) (w : List A) (r : ℕ)
    (h : w.length = js.length) : row z i js w r = z.co r i js (word w) := by
  rw [row,dif_pos h]
  rfl

def table (i : Bool) (js : List Bool) : V k A →ₗ[k] PolynomialModule k (L k A) :=
  Finsupp.linearCombination k fun w : FreeMonoid A => row z i js (FreeMonoid.toList w)

theorem table_word (i : Bool) (js : List Bool) (w : List A) :
    table z i js (word w) = row z i js w := by
  let u : FreeMonoid A → PolynomialModule k (L k A) :=
    fun v => row z i js (FreeMonoid.toList v)
  change (Finsupp.linearCombination k u) (Finsupp.single (FreeMonoid.ofList w) 1) =
    u (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=u) k 1 _).trans (one_smul _ _)

theorem table_ev (i : Bool) (w : Prism.Path k A) (r : ℕ) :
    table z i (labels w) (tensor w) r = ev (z.co r) i w := by
  have ht : tensor w ∈ Supported k (fun u => u.length = w.length) :=
    product_length Prod.fst w
  let πr : PolynomialModule k (L k A) →ₗ[k] L k A := Finsupp.lapply r
  let B : Co k A := πr.comp (table z i (labels w)) - z.co r i (labels w)
  have b : (letter.comp B) (tensor w) ∈ (⊥ : Submodule k (V k A)) := by
    apply map_mem_of_single
    intro j hj
    have he : (FreeMonoid.toList j).length = w.length := (Finsupp.mem_supported k _).mp ht hj
    change letter (B (word (FreeMonoid.toList j))) ∈ _
    rw [Submodule.mem_bot]
    change letter (table z i (labels w) (word (FreeMonoid.toList j)) r -
      z.co r i (labels w) (word (FreeMonoid.toList j))) = 0
    rw [table_word,row_apply z _ _ _ _ (by simpa only [labels,List.length_map] using he),
      sub_self,map_zero]
  rw [Submodule.mem_bot,LinearMap.comp_apply] at b
  have e := congrArg corestrict b
  rw [cogenerator,map_zero] at e
  exact sub_eq_zero.mp e

theorem eval_of_mem {M : Type*} [AddCommGroup M] [Module k M]
    (B : Submodule k M) (P : PolynomialModule k M)
    (h : ∀ r, P r ∈ B) (t : k) : PolynomialModule.eval t P ∈ B := by
  have m : PolynomialModule.map k B.mkQ P = 0 := by
    change (PolynomialModule.map k B.mkQ P : ℕ →₀ (M ⧸ B)) = 0
    apply Finsupp.ext
    intro r
    exact (Submodule.Quotient.mk_eq_zero B).mpr (h r)
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change B.mkQ (PolynomialModule.eval t P) = 0
  rw [← PolynomialModule.eval_map k B.mkQ P t,m,map_zero]

def paths (t : k) : Prism.Family k A :=
  fun i js => (PolynomialModule.eval t).comp (table z i js)

theorem paths_grade (t : k) (i : Bool) (js : List Bool) {v : V k A}
    (hv : v ∈ Homogeneous k g q) : Grade g (q+p) (paths z t i js v) := by
  have a : letter (paths z t i js v) ∈ Homogeneous k g (q+p) := by
    change (letter.comp (paths z t i js)) v ∈ _
    apply map_mem_of_single
    intro j hj
    have he : degree g (FreeMonoid.toList j) = q := (Finsupp.mem_supported k _).mp hv hj
    change letter (paths z t i js (word (FreeMonoid.toList j))) ∈ _
    apply letter_grade
    let B : Submodule k (L k A) := Finsupp.supported k k {a : A | g a = q+p}
    have hb : ∀ x : L k A, x ∈ B ↔ Grade g (q+p) x := fun _ => Finsupp.mem_supported k _
    apply (hb _).mp
    change PolynomialModule.eval t (table z i js (word (FreeMonoid.toList j))) ∈ B
    rw [table_word]
    apply eval_of_mem
    intro r
    by_cases h : (FreeMonoid.toList j).length = js.length
    · rw [row_apply z i js _ r h]
      apply (hb _).mpr
      rw [← he]
      exact z.grade r i js (word_grade g _)
    · rw [row,dif_neg h]
      exact B.zero_mem
  simpa only [cogenerator] using from_word a

variable [Infinite k]

theorem test (r : ℕ) (i : Bool) (w : Prism.Path k A) :
    Known r (fun t => ev (paths z t) i w) (ev (z.co r) i w) := by
  change Known r (sections k (L k A) (table z i (labels w) (tensor w))) _
  exact ⟨⟨_,rfl⟩,(extract_section _ r).trans (table_ev z i w r)⟩

#print axioms table_ev
#print axioms paths_grade
#print axioms test
end MixedSpecialization
end HigherReconstruction.Characteristic.DiagonalBar
end
