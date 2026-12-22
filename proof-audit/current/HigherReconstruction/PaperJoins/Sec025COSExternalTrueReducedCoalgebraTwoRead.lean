import HigherReconstruction.PaperJoins.Sec025COSActualGridTwoCogenerators
/-! Suffix to actual_grid_two_cogenerators. The external coalgebra law
below is on ONE genuine coloured positive path, before projections, and
does not involve native expand or the chain law. The two endpoint terms
are plain raw tensor coaugmentations after forgetting their FIXED tags;
they are not the two objects' categorical identities. In the reduced bar
they are absent, and both die immediately under π₁ ⊗ π₁. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
variable {k A B O : Type} [Field k]

/-- No enumeration of all partitions: the actual native cofree lift
preserves coproduct and restricts to the given Taylor cogenerators. -/
theorem actualCOSTwoCogenerators_expand21 (F : List A → Letters k B) (x : Words k A) :
    actualCOSTwoCogenerators21 k B (expand F x) =
      TensorProduct.map (taylor F) (taylor F) (deconcat x) := by
  let p : Words k B →ₗ[k] Letters k B := corestrict
  let T := TensorProduct.map p p
  have hΔ := LinearMap.congr_fun (BarTriangular.expand_is_coalgebra F) x
  have hp (v : Words k A) : p (expand F v) = taylor F v :=
    LinearMap.congr_fun (BarVariation.corestrict_expand F) v
  have hm (z : Words k A ⊗[k] Words k A) :
      T (TensorProduct.map (expand F) (expand F) z) =
        TensorProduct.map (taylor F) (taylor F) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change TensorProduct.map p p (TensorProduct.map (expand F) (expand F) (a ⊗ₜ[k] b)) = _
      simp only [TensorProduct.map_tmul,hp]
    | add a b ha hb => simp only [map_add,ha,hb]
  exact (congrArg T hΔ).trans (hm _)

/-- R is the actual reduced external bar output on one path; R[] is its
zero extension, not a unit of any endomorphism algebra. No values of R
on noncomposable input words are used. coal is precisely the ordinary
degree-zero coalgebra law on the specified original bar tensor; source and
target coaugmentations are understood at their original endpoints. -/
theorem actualCOS_two_read_of_external_reduced_coalgebra21
    (H : Incidence A O) (F : List A → Letters k B) (R : List A → Words k B)
    (empty : R [] = 0)
    (one : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] → corestrict (R w) = F w)
    {i j : O} {w : List A} (path : H.Path i j w) (_positive : w ≠ [])
    (coal : deconcat (R w) =
      (1 : Words k B) ⊗ₜ[k] (R w) + (R w) ⊗ₜ[k] (1 : Words k B) +
        ((splits w).map fun s => R s.1 ⊗ₜ[k] R s.2).sum) :
    actualCOSTwoCogenerators21 k B (R w) =
      actualCOSTwoCogenerators21 k B (expand F (word w)) := by
  let p : Words k B →ₗ[k] Letters k B := corestrict
  let T := TensorProduct.map p p
  let U := TensorProduct.map (taylor F) (taylor F)
  have p0 : p (1 : Words k B) = 0 := corestrict_word (k:=k) ([] : List B)
  have h1 {r s : O} {v : List A} (hv : H.Path r s v) : p (R v) = taylor F (word v) := by
    cases v with
    | nil => rw [empty,map_zero,taylor_word]
    | cons a u => exact (one hv (by simp)).trans (taylor_word F (a::u)).symm
  have singleCut (s : List A × List A) (hs : s ∈ splits w) :
      T (R s.1 ⊗ₜ[k] R s.2) = U (word s.1 ⊗ₜ[k] word s.2) := by
    rcases s with ⟨l,r⟩
    obtain ⟨z,hl,hr⟩ := cut (show H.Path i j (l++r) by rwa [mem_splits.mp hs])
    change TensorProduct.map p p (R l ⊗ₜ[k] R r) =
      TensorProduct.map (taylor F) (taylor F) (word l ⊗ₜ[k] word r)
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul,h1 hl,h1 hr]
  have listEq : (splits w).map (fun s => T (R s.1 ⊗ₜ[k] R s.2)) =
      (splits w).map (fun s => U (word s.1 ⊗ₜ[k] word s.2)) :=
    List.map_congr_left singleCut
  have endsL : T ((1 : Words k B) ⊗ₜ[k] R w) = 0 := by
    change TensorProduct.map p p _ = _
    rw [TensorProduct.map_tmul,p0,TensorProduct.zero_tmul]
  have endsR : T (R w ⊗ₜ[k] (1 : Words k B)) = 0 := by
    change TensorProduct.map p p _ = _
    rw [TensorProduct.map_tmul,p0,TensorProduct.tmul_zero]
  rw [actualCOSTwoCogenerators_expand21]
  change T (deconcat (R w)) = U (deconcat (word w))
  rw [coal,deconcat_word,map_add,map_add,endsL,endsR,zero_add,zero_add]
  simpa only [map_list_sum,List.map_map,Function.comp_def] using congrArg List.sum listEq

#print axioms actualCOSTwoCogenerators_expand21
#print axioms actualCOS_two_read_of_external_reduced_coalgebra21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end