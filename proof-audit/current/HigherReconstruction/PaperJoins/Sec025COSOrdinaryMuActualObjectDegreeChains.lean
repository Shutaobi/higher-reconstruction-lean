import HigherReconstruction.PaperJoins.Sec025COSOrdinarySourceMixedFiber
import HigherReconstruction.PaperJoins.Sec025COSAllArityActualHomTensorRetract

/-! Source operations on arbitrary physical object and ordinary degree chains.
A chain is indexed ONLY by i,j; the first ordinary homogeneous degree p;
and a list of further (next object,ordinary degree) pairs. No basis label
is needed to form the tensor. A zero factor is therefore covered too. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical TensorProduct
variable {k A O : Type} [Field k]

abbrev PhysicalSourceSlot21 (H : Incidence A O) (g : A → ℤ) (i j : O) (p : ℤ) :=
  {z : HomLabel H i j // labels H g i j z = p-1}

def physicalChainEnd21 : O → List (O × ℤ) → O
  | j, [] => j
  | _, (t,_) :: s => physicalChainEnd21 t s

def physicalChainDegree21 {O : Type} : ℤ → List (O × ℤ) → ℤ
  | p, [] => p-1
  | p, (_,q) :: s => p-1 + physicalChainDegree21 q s

def physicalChainTuple21 (H : Incidence A O) (g : A → ℤ) :
    O → O → ℤ → List (O × ℤ) → Type
  | i,j,p,[] => PhysicalSourceSlot21 H g i j p
  | i,j,p,(t,q)::s => PhysicalSourceSlot21 H g i j p × physicalChainTuple21 H g j t q s

def physicalSourceTensor21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) :
    O → O → ℤ → List (O × ℤ) → ModuleCat.{0} k
  | i,j,p,[] => ModuleCat.of k ((zeroCode k (labels H g i j)).X p)
  | i,j,p,(t,q)::s => ModuleCat.of k
      ((zeroCode k (labels H g i j)).X p ⊗[k] (physicalSourceTensor21 k H g j t q s : Type))

def physicalChainBasis21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) :
    (i j : O) → (p : ℤ) → (s : List (O × ℤ)) →
    (physicalSourceTensor21 k H g i j p s : Type) ≃ₗ[k] (physicalChainTuple21 H g i j p s →₀ k)
  | i,j,p,[] => originalCOSHomCoordinates21 k H g i j p
  | i,j,p,(t,q)::s =>
    (TensorProduct.congr (originalCOSHomCoordinates21 k H g i j p)
      (physicalChainBasis21 k H g j t q s)).trans (_root_.finsuppTensorFinsupp' k _ _)

def physicalChainWord21 (H : Incidence A O) (g : A → ℤ) :
    (i j : O) → (p : ℤ) → (s : List (O × ℤ)) → physicalChainTuple21 H g i j p s → List A
  | _,_,_,[],x => [x.val.val]
  | _,j,_,(t,q)::s,x => x.1.val.val :: physicalChainWord21 H g j t q s x.2

private theorem physicalChainPath21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i j : O) (p : ℤ) (s : List (O × ℤ)) (x : physicalChainTuple21 H g i j p s),
      H.Path i (physicalChainEnd21 j s) (physicalChainWord21 H g i j p s x)
  | _,_,_,[],x => .cons x.val.property.1 x.val.property.2 (.nil _)
  | _,j,_,(t,q)::s,x => .cons x.1.val.property.1 x.1.val.property.2
      (physicalChainPath21 H g j t q s x.2)

private theorem physicalChainGrade21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i j : O) (p : ℤ) (s : List (O × ℤ)) (x : physicalChainTuple21 H g i j p s),
      degree g (physicalChainWord21 H g i j p s x) = physicalChainDegree21 p s
  | _,_,p,[],x => by
    change degree g [x.val.val] = p-1
    have h : degree g [x.val.val] = g x.val.val := by simp [degree]
    exact h.trans x.property
  | i,j,p,(t,q)::s,x => by
    let w := physicalChainWord21 H g j t q s x.2
    have h : degree g (x.1.val.val :: w) = g x.1.val.val + degree g w := by simp [degree]
    change degree g (x.1.val.val :: w) = p-1 + physicalChainDegree21 q s
    rw [h,show g x.1.val.val = p-1 from x.1.property,physicalChainGrade21 H g j t q s x.2]

/-- Every ordinary μ_r is homogeneous of degree 2-r, hence target
degree G+2, where G is the sum of suspended degrees. The retag changes
only the proof of homogeneity; all coefficients of W's row are retained. -/
private def physicalMuAtom21 {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) (i j : O) (p : ℤ) (s : List (O × ℤ))
    (x : physicalChainTuple21 H g i j p s) :
    (zeroCode k (labels H g i (physicalChainEnd21 j s))).X (physicalChainDegree21 p s + 2) := by
  let y := actualOrdinaryCOSSourceOp21 W (physicalChainWord21 H g i j p s x)
    (physicalChainPath21 H g i j p s x)
  refine ⟨y.val, ?_⟩
  rw [←physicalChainGrade21 H g i j p s x]
  exact y.property

def actualOrdinaryCOS_mu_on_object_chain21 {H : Incidence A O} {g : A → ℤ}
    {u : O → A} {m : Ops k A} (W : Objectwise H g u m)
    (i j : O) (p : ℤ) (s : List (O × ℤ)) :
    (physicalSourceTensor21 k H g i j p s : Type) →ₗ[k]
      (zeroCode k (labels H g i (physicalChainEnd21 j s))).X (physicalChainDegree21 p s + 2) :=
  (Finsupp.linearCombination k (physicalMuAtom21 W i j p s)).comp
    (physicalChainBasis21 k H g i j p s).toLinearMap

theorem actualOrdinaryCOS_object_chain_atom21 {H : Incidence A O} {g : A → ℤ}
    {u : O → A} {m : Ops k A} (W : Objectwise H g u m)
    (i j : O) (p : ℤ) (s : List (O × ℤ)) (x : physicalChainTuple21 H g i j p s) :
    mixed H i (physicalChainEnd21 j s)
        (actualOrdinaryCOS_mu_on_object_chain21 W i j p s
          ((physicalChainBasis21 k H g i j p s).symm (Finsupp.single x 1))).val =
      koszulSign k (cosDesuspGamma21 g (physicalChainWord21 H g i j p s x)) •
        m (physicalChainWord21 H g i j p s x) := by
  change mixed H i _ ((Finsupp.linearCombination k (physicalMuAtom21 W i j p s))
    ((physicalChainBasis21 k H g i j p s)
      ((physicalChainBasis21 k H g i j p s).symm (Finsupp.single x 1)))).val = _
  rw [LinearEquiv.apply_symm_apply,Finsupp.linearCombination_single,one_smul]
  exact actualOrdinaryCOSSourceOp_coordinates21 W _ (physicalChainPath21 H g i j p s x)

/-- This is a property of the ORIGINAL degree-supported Hom slot, not a
supplementary nonemptiness hypothesis. If any one slot has no basis index,
the entire tensor and all its Taylor evaluations vanish. -/
def physicalShapeEmptySlot21 (H : Incidence A O) (g : A → ℤ) :
    O → O → ℤ → List (O × ℤ) → Prop
  | i,j,p,[] => IsEmpty (PhysicalSourceSlot21 H g i j p)
  | i,j,p,(t,q)::s => IsEmpty (PhysicalSourceSlot21 H g i j p) ∨ physicalShapeEmptySlot21 H g j t q s

private theorem physicalEmptyElim21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i j : O) (p : ℤ) (s : List (O × ℤ)), physicalShapeEmptySlot21 H g i j p s →
      physicalChainTuple21 H g i j p s → False
  | _,_,_,[],e,x => e.false x
  | _,j,_,(t,q)::s,e,x => e.elim (fun no => no.false x.1)
      (fun no => physicalEmptyElim21 H g j t q s no x.2)

theorem actualCOS_sourceTensor_emptySlot21 (H : Incidence A O) (g : A → ℤ)
    (i j : O) (p : ℤ) (s : List (O × ℤ)) (h : physicalShapeEmptySlot21 H g i j p s)
    (v : (physicalSourceTensor21 k H g i j p s : Type)) : v = 0 := by
  apply (physicalChainBasis21 k H g i j p s).injective
  ext x
  exact (physicalEmptyElim21 H g i j p s h x).elim

#print axioms actualOrdinaryCOS_object_chain_atom21
#print axioms actualCOS_sourceTensor_emptySlot21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end