import HigherReconstruction.PaperJoins.Sec025COSOriginalPositivePathBarChain
import Mathlib.Algebra.DirectSum.Module
/-! Suffix to the positive-path reader; import Mathlib.Algebra.DirectSum.Module.
The domain is the actual coloured reduced bar coproduct, with one summand
for the genuine intermediate object and no inserted global unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation
open scoped Classical DirectSum TensorProduct
variable {k A B O Y : Type} [Field k]

abbrev ActualPositiveHom21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :=
  OriginalPositivePath21 H i j →₀ k
abbrev ActualProperCutSpace21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :=
  ⨁ t : O, ActualPositiveHom21 k H i t ⊗[k] ActualPositiveHom21 k H t j

private def properSite21 (k : Type) [Field k] (H : Incidence A O) (i j : O)
    (s : List A × List A) : ActualProperCutSpace21 k H i j :=
  if e : ∃ t, (H.Path i t s.1 ∧ s.1 ≠ []) ∧ (H.Path t j s.2 ∧ s.2 ≠ []) then
    DirectSum.lof k O (fun t => ActualPositiveHom21 k H i t ⊗[k] ActualPositiveHom21 k H t j)
      e.choose ((Finsupp.single ⟨s.1,e.choose_spec.1⟩ 1) ⊗ₜ[k] (Finsupp.single ⟨s.2,e.choose_spec.2⟩ 1))
  else 0

def actualCOSColoredCoproduct21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :
    ActualPositiveHom21 k H i j →ₗ[k] ActualProperCutSpace21 k H i j :=
  Finsupp.linearCombination k (fun a : OriginalPositivePath21 H i j =>
    ((splits a.val).map (properSite21 k H i j)).sum)

def actualCOSColoredCutRead21 [AddCommMonoid Y] [Module k Y] (H : Incidence A O)
    (f : ∀ i j, ActualPositiveHom21 k H i j →ₗ[k] Y) (i j : O) :
    ActualProperCutSpace21 k H i j →ₗ[k] Y ⊗[k] Y :=
  DirectSum.toModule k O _ (fun t => TensorProduct.map (f i t) (f t j))

/-- No dropping of noncomposable terms: the given source word actually is a
path, and the project's cut lemma provides its real shared middle. The two
unbased empty pieces die because the reader annihilates the empty tensor. -/
private theorem properSite_read21 [AddCommMonoid Y] [Module k Y] (H : Incidence A O)
    (L : Words k A →ₗ[k] Y) (h0 : L 1 = 0) {i j : O} (a : OriginalPositivePath21 H i j)
    (s : List A × List A) (hs : s ∈ splits a.val) :
    actualCOSColoredCutRead21 H (fun i j => L.comp (originalPositiveIntoWords21 k H i j)) i j
      (properSite21 k H i j s) = TensorProduct.map L L (word s.1 ⊗ₜ[k] word s.2) := by
  rcases s with ⟨l,r⟩
  obtain ⟨t,pl,pr⟩ := cut (show H.Path i j (l++r) by
    rw [mem_splits.mp hs]
    exact a.property.1)
  by_cases eq : ∃ t, (H.Path i t l ∧ l ≠ []) ∧ (H.Path t j r ∧ r ≠ [])
  · simp only [properSite21,dif_pos eq,actualCOSColoredCutRead21,DirectSum.toModule_lof,
      TensorProduct.map_tmul,LinearMap.comp_apply,originalPositiveIntoWords_atom21]
  · simp only [properSite21,dif_neg eq,map_zero,TensorProduct.map_tmul]
    by_cases el : l = []
    · rw [el,word_nil,h0,TensorProduct.zero_tmul]
    · have er : r = [] := by
        by_contra nr
        exact eq ⟨t,⟨pl,el⟩,pr,nr⟩
      rw [er,word_nil,h0,TensorProduct.tmul_zero]

/-- Compare the actual coproducts as genuine maps on ALL positive Hom tensors.
L = corestrict (target), or taylor F (source); in both cases L 1 = 0. -/
theorem actualCOSColoredCoproduct_read21 [AddCommMonoid Y] [Module k Y] (H : Incidence A O)
    (L : Words k A →ₗ[k] Y) (h0 : L 1 = 0) (i j : O) :
    (actualCOSColoredCutRead21 H (fun i j => L.comp (originalPositiveIntoWords21 k H i j)) i j).comp
      (actualCOSColoredCoproduct21 k H i j) =
    (TensorProduct.map L L).comp (deconcat.comp (originalPositiveIntoWords21 k H i j)) := by
  let RD := actualCOSColoredCutRead21 H (fun i j => L.comp (originalPositiveIntoWords21 k H i j)) i j
  let D := actualCOSColoredCoproduct21 k H i j
  let I := originalPositiveIntoWords21 k H i j
  let Q := TensorProduct.map L L
  have atom (a : OriginalPositivePath21 H i j) :
      (RD.comp D) (Finsupp.single a 1) = (Q.comp (deconcat.comp I)) (Finsupp.single a 1) := by
    change RD ((Finsupp.linearCombination k (fun v : OriginalPositivePath21 H i j =>
        ((splits v.val).map (properSite21 k H i j)).sum)) (Finsupp.single a 1)) =
      Q (deconcat (originalPositiveIntoWords21 k H i j (Finsupp.single a 1)))
    rw [Finsupp.linearCombination_single,one_smul,originalPositiveIntoWords_atom21,deconcat_word]
    simp only [map_list_sum,List.map_map,Function.comp_def]
    exact congrArg List.sum (List.map_congr_left (properSite_read21 H L h0 a))
  apply Finsupp.lhom_ext
  intro a c
  have h : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
  rw [h]
  simpa only [map_smul] using congrArg (fun y => c • y) (atom a)

/-- The intrinsic second map of the same rho: in a summand indexed by t,
the two maps are rho(i,t) and rho(t,j). No arbitrary rearrangement of objects. -/
def actualCOSColoredCutMap21 (H : Incidence A O) (G : Incidence B O)
    (rho : ∀ i j, ActualPositiveHom21 k H i j →ₗ[k] ActualPositiveHom21 k G i j) (i j : O) :
    ActualProperCutSpace21 k H i j →ₗ[k] ActualProperCutSpace21 k G i j :=
  DirectSum.toModule k O _ (fun t =>
    (DirectSum.lof k O (fun t => ActualPositiveHom21 k G i t ⊗[k] ActualPositiveHom21 k G t j) t).comp
      (TensorProduct.map (rho i t) (rho t j)))

theorem actualCOSColoredCutRead_map21 [AddCommMonoid Y] [Module k Y]
    (H : Incidence A O) (G : Incidence B O)
    (rho : ∀ i j, ActualPositiveHom21 k H i j →ₗ[k] ActualPositiveHom21 k G i j)
    (f : ∀ i j, ActualPositiveHom21 k G i j →ₗ[k] Y) (i j : O) :
    (actualCOSColoredCutRead21 G f i j).comp (actualCOSColoredCutMap21 H G rho i j) =
      actualCOSColoredCutRead21 H (fun r s => (f r s).comp (rho r s)) i j := by
  apply DirectSum.linearMap_ext
  intro t
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearMap.comp_apply,actualCOSColoredCutRead21,actualCOSColoredCutMap21,
      DirectSum.toModule_lof,TensorProduct.map_tmul]
  | add a b ha hb => simp only [map_add,ha,hb]

#print axioms actualCOSColoredCoproduct_read21
#print axioms actualCOSColoredCutRead_map21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end