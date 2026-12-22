import HigherReconstruction.PaperJoins.Sec025COSOrdinaryMuActualObjectDegreeChains

/-! The two ordinary operations inside ONE genuine suspended Stasheff
summand. The left/right words have their actual endpoints; the middle
tensor has specified objects and ordinary degrees, but its entries are
arbitrary vectors. There is no premised chain law or square here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A}

private theorem nestedPhaseSquare21 (d : ℤ) :
    koszulSign k d * koszulSign k d = 1 := by
  unfold koszulSign
  split <;> simp

private def nestedTruePaste21 (l r : List A) : Letters k A →ₗ[k] Words k A :=
  (BarMarked.rightMul (word r)).comp ((BarMarked.leftMul (word l)).comp letter)

private theorem nestedTruePaste_single21 (l r : List A) (a : A) :
    nestedTruePaste21 (k:=k) l r (Finsupp.single a 1) = word (l ++ a :: r) := by
  change (word l * letter (Finsupp.single a (1:k))) * word r = _
  rw [letter_single,one_smul]
  exact (((congrArg (fun z : Words k A => z * word r) (word_append l [a]).symm).trans
    (word_append (l++[a]) r).symm)).trans
      (congrArg (word (k:=k)) (by simp [List.append_assoc]))

private theorem nestedTaylorWord21 (m : Ops k A) {w : List A} (h : w ≠ []) :
    taylor (-m) (word w) = -(m w) := by
  cases w with
  | nil => exact (h rfl).elim
  | cons a s => exact taylor_word (-m) (a :: s)

/-- Outer ordinary mu, evaluated on the actual intervening endpoint Hom.
Both the scalar -1 in COS (1.1) and the tensor-of-shifts sign are present.
The codomain inclusion is the true mixed endpoint, not an endomorphism. -/
def actualOrdinaryCOS_pastedOuterTaylor21 (W : Objectwise H g u m) {I S T J : O}
    (l : {w : List A // H.Path I S w}) (r : {w : List A // H.Path T J w}) :
    (HomLabel H S T →₀ k) →ₗ[k] Letters k A :=
  Finsupp.linearCombination k fun a : HomLabel H S T =>
    (-(koszulSign k (cosDesuspGamma21 g (l.val ++ a.val :: r.val)))) •
      mixed H I J (actualOrdinaryCOSSourceOp21 W (l.val ++ a.val :: r.val)
        (path_join l.property (.cons a.property.1 a.property.2 r.property))).val

private theorem nestedOuter_read21 (W : Objectwise H g u m) {I S T J : O}
    (l : {w : List A // H.Path I S w}) (r : {w : List A // H.Path T J w})
    (y : HomLabel H S T →₀ k) :
    actualOrdinaryCOS_pastedOuterTaylor21 W l r y =
      taylor (-m) (nestedTruePaste21 l.val r.val (mixed H S T y)) := by
  let F := actualOrdinaryCOS_pastedOuterTaylor21 W l r
  let G := (taylor (-m)).comp ((nestedTruePaste21 l.val r.val).comp (mixed H S T))
  have onOne (a : HomLabel H S T) : F (Finsupp.single a 1) = G (Finsupp.single a 1) := by
    change (Finsupp.linearCombination k _) (Finsupp.single a 1) =
      taylor (-m) (nestedTruePaste21 l.val r.val (mixed H S T (Finsupp.single a 1)))
    rw [Finsupp.linearCombination_single,one_smul,actualOrdinaryCOSSourceOp_coordinates21,
      smul_smul,neg_mul,nestedPhaseSquare21,neg_one_smul]
    have mix : mixed H S T (Finsupp.single a (1:k)) = Finsupp.single a.val 1 := by
      rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rw [mix,nestedTruePaste_single21,nestedTaylorWord21 m (by simp)]
  have h : F = G := by
    apply Finsupp.lhom_ext
    intro a c
    have sc : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
    rw [sc,map_smul,map_smul,onOne]
  exact LinearMap.congr_fun h y

/-- Coordinate map of COS (1.1) in the middle homogeneous tensor. No
permutation of arrows or assumption that an empty Hom has a basis label.
The external operation takes the original ordinary tensor after this map. -/
def actualOrdinaryCOS_innerDesuspension21 (H : Incidence A O) (g : A → ℤ)
    (i j : O) (p : ℤ) (s : List (O × ℤ)) :
    (physicalSourceTensor21 k H g i j p s : Type) →ₗ[k] (physicalSourceTensor21 k H g i j p s : Type) :=
  let E := physicalChainBasis21 k H g i j p s
  (Finsupp.linearCombination k fun x : physicalChainTuple21 H g i j p s =>
    (-(koszulSign k (cosDesuspGamma21 g (physicalChainWord21 H g i j p s x)))) •
      E.symm (Finsupp.single x 1)).comp E.toLinearMap

/-- A complete term of pi_1 b^2, read through the TWO actual ordinary
Taylor operations, for arbitrary input in the specified inner Hom tensor.
The signed inserted word is exactly [L,m(w),R], in this order. -/
theorem actualOrdinaryCOS_nestedPhysicalBarSite21 (W : Objectwise H g u m)
    {I J : O} (i j : O) (p : ℤ) (s : List (O × ℤ))
    (l : {w : List A // H.Path I i w})
    (r : {w : List A // H.Path (physicalChainEnd21 j s) J w})
    (v : (physicalSourceTensor21 k H g i j p s : Type)) :
    taylor (-m) ((Finsupp.linearCombination k
      (fun x : physicalChainTuple21 H g i j p s =>
        insertAt g (-m) (l.val,physicalChainWord21 H g i j p s x,r.val)))
        (physicalChainBasis21 k H g i j p s v)) =
    koszulSign k (degree g l.val) • actualOrdinaryCOS_pastedOuterTaylor21 W l r
      (actualOrdinaryCOS_mu_on_object_chain21 W i j p s
        (actualOrdinaryCOS_innerDesuspension21 (k:=k) H g i j p s v)).val := by
  let X := physicalChainTuple21 H g i j p s
  let E := physicalChainBasis21 k H g i j p s
  let w := physicalChainWord21 H g i j p s
  let mu := actualOrdinaryCOS_mu_on_object_chain21 W i j p s
  let D : (X →₀ k) →ₗ[k] (physicalSourceTensor21 k H g i j p s : Type) :=
    Finsupp.linearCombination k fun x : X =>
      (-(koszulSign k (cosDesuspGamma21 g (w x)))) • E.symm (Finsupp.single x 1)
  let get := (Fiber k (labels H g i (physicalChainEnd21 j s))
    ((physicalChainDegree21 p s + 2)-1)).subtype
  let F := (taylor (-m)).comp (Finsupp.linearCombination k
    (fun x : X => insertAt g (-m) (l.val,w x,r.val)))
  let G := koszulSign k (degree g l.val) •
    ((actualOrdinaryCOS_pastedOuterTaylor21 W l r).comp (get.comp (mu.comp D)))
  have onOne (x : X) : F (Finsupp.single x 1) = G (Finsupp.single x 1) := by
    have hx : mixed H i (physicalChainEnd21 j s) (mu (D (Finsupp.single x 1))).val =
        -(m (w x)) := by
      change mixed H i _ (mu ((Finsupp.linearCombination k _) (Finsupp.single x 1))).val = _
      rw [Finsupp.linearCombination_single,one_smul,map_smul]
      change mixed H i _ ((-(koszulSign k (cosDesuspGamma21 g (w x)))) •
        (actualOrdinaryCOS_mu_on_object_chain21 W i j p s (E.symm (Finsupp.single x 1))).val) = _
      rw [map_smul,actualOrdinaryCOS_object_chain_atom21,smul_smul,neg_mul,nestedPhaseSquare21,neg_one_smul]
    change taylor (-m) ((Finsupp.linearCombination k _) (Finsupp.single x 1)) =
      koszulSign k (degree g l.val) • actualOrdinaryCOS_pastedOuterTaylor21 W l r
        (mu (D (Finsupp.single x 1))).val
    rw [Finsupp.linearCombination_single,one_smul,nestedOuter_read21,hx]
    change taylor (-m) (koszulSign k (degree g l.val) • nestedTruePaste21 l.val r.val (-(m (w x)))) = _
    exact map_smul _ _ _
  have h : F = G := by
    apply Finsupp.lhom_ext
    intro x c
    have sc : Finsupp.single x c = c • Finsupp.single x (1:k) := by simp
    rw [sc,map_smul,map_smul,onOne]
  exact LinearMap.congr_fun h (E v)

#print axioms actualOrdinaryCOS_nestedPhysicalBarSite21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end