import HigherReconstruction.PCBinLimit
import HigherReconstruction.PCPairingCone

/-!
# Degreewise inverse-limit presentations for the two kinds of words

The degree-zero target uses the ordinary module topology; positive
terms have exactly the all-open-pairs completed tensor topology.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)

def moduleView [IsAdicComplete I N] : View N N (ModuleQuot R N I) where
  put := id
  out j := moduleMk k R N I j
  step j := moduleDown k R N I (Nat.le_succ j)
  natural _ _ := rfl
  onto j := moduleMk_surj k R N I j
  ext _ _ h := (completeAugmentation k R N I).injective (Subtype.ext (funext h))
  full z h := by
    let v : Complete k R N I 0 := ⟨z,h⟩
    obtain ⟨x,hx⟩ := (completeAugmentation k R N I).surjective v
    exact ⟨x,fun j => congrArg (fun w : Complete k R N I 0 => w.val j) hx⟩

theorem moduleView_top [IsAdicComplete I N] :
    (moduleView k R N I).topology = (adicBasis I N).topology := by
  rw [module_topology k R N I,Chart.topology_eq]
  rfl

def tensorView (q : ℕ) :
    View (Two k R N M q) (TwoK k R N M I q) (fun j => Left k R N I q j ⊗[k] ModuleQuot R M I j) where
  put := barCompletion k R N M I q
  out j x := (twoEquiv k R N M I q x).val j
  step j := (leftChart k R N I q).bond (moduleChart k R M I) j
  natural j x := (twoEquiv k R N M I q x).property j
  onto j := by
    intro z
    have hs : Function.Surjective
        (reduceTwo (quotientArrow k R N I j) (quotientArrow k R M I j) q) :=
      TensorProduct.map_surjective (reduction_surj k R N I q j) (moduleMk_surj k R M I j)
    obtain ⟨x,rfl⟩ := hs z
    exact ⟨x,completeTwo_eval k R N M I q j x⟩
  ext _ _ h := (twoEquiv k R N M I q).injective (Subtype.ext (funext h))
  full z h := by
    let v : TwoLimit k R N M I q := ⟨z,h⟩
    obtain ⟨x,hx⟩ := (twoEquiv k R N M I q).surjective v
    exact ⟨x,fun j => congrArg (fun w : TwoLimit k R N M I q => w.val j) hx⟩

theorem tensorView_top (q : ℕ) :
    (tensorView k R N M I q).topology = fieldTop k R N M I q := by
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    letI := (tensorView k R N M I q).topology
    letI := fieldTop k R N M I q
    letI := levelTop k R N M I q
    have ht : @Continuous _ _ (tensorView k R N M I q).topology (levelTop k R N M I q)
        (twoEquiv k R N M I q) :=
      point_factor _ _ _ (fun j => ⟨j,id,fun _ => rfl⟩)
    have hi := Chart.inverse_continuous (leftChart k R N I q) (moduleChart k R M I)
    have he : (twoEquiv k R N M I q).symm ∘ (twoEquiv k R N M I q) = id :=
      funext fun _ => (twoEquiv k R N M I q).symm_apply_apply _
    rw [← he]
    exact @Continuous.comp _ _ _ (tensorView k R N M I q).topology (levelTop k R N M I q)
      (fieldTop k R N M I q) _ _ hi ht
  · apply continuous_id_iff_le.mp
    apply continuous_point
    intro j
    letI := fieldTop k R N M I q
    letI := levelTop k R N M I q
    letI : TopologicalSpace (Left k R N I q j ⊗[k] ModuleQuot R M I j) := ⊥
    exact (point_continuous (fun z : TwoLimit k R N M I q => z.val) j).comp
      (Chart.limit_continuous (leftChart k R N I q) (moduleChart k R M I))

#print axioms moduleView
#print axioms moduleView_top
#print axioms tensorView
#print axioms tensorView_top
end HigherReconstruction.PCTensor.Bar
