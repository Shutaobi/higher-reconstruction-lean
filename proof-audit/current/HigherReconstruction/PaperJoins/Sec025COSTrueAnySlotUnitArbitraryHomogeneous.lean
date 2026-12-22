import HigherReconstruction.PaperJoins.Sec025COSOrdinaryMuActualObjectDegreeChains
import HigherReconstruction.PaperJoins.Sec025COSOriginalOrdinaryGenuineSourceUnit

/-! Strict unitality with arbitrary homogeneous entries at EVERY other
position. A literal unit is equality of the actual coordinate, never
merely equality of a cohomology class. No independence of the two colors. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical TensorProduct BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- Ordinary vectors in the original fixed Hom slots, as opposed to
physicalChainTuple21 which indexes only their basis monomials. -/
def actualCOShomInputs21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) :
    O → O → ℤ → List (O×ℤ) → Type
  | i,j,p,[] => (zeroCode k (labels H g i j)).X p
  | i,j,p,(t,q)::s => (zeroCode k (labels H g i j)).X p × actualCOShomInputs21 k H g j t q s

def actualCOSpureHomTensor21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) :
    (i j : O) → (p : ℤ) → (s : List (O×ℤ)) → actualCOShomInputs21 k H g i j p s →
    (physicalSourceTensor21 k H g i j p s : Type)
  | _,_,_,[],v => v
  | _,j,_,(t,q)::s,v => v.1 ⊗ₜ[k] actualCOSpureHomTensor21 k H g j t q s v.2

def actualCOSpureHasLiteralUnit21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) (u : O → A) :
    (i j : O) → (p : ℤ) → (s : List (O×ℤ)) → actualCOShomInputs21 k H g i j p s → Prop
  | i,j,_,[],v => mixed H i j v.val = Finsupp.single (u i) (1:k)
  | i,j,_,(t,q)::s,v => mixed H i j v.1.val = Finsupp.single (u i) (1:k) ∨
    actualCOSpureHasLiteralUnit21 k H g u j t q s v.2

theorem actualCOS_literalUnit_meets_mark21 (W : Objectwise H g u m) (i : O) :
    mixed H i i (unitCell (k:=k) (labels H g i i) (W.corner_unit i) (W.corner_unit_degree i)).val =
      Finsupp.single (u i) 1 := by
  change mixed H i i (Finsupp.single (W.corner_unit i) (1:k)) = _
  rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

private theorem trueSlotHit21 {i j : O} {p : ℤ} (v : (zeroCode k (labels H g i j)).X p)
    (z : PhysicalSourceSlot21 H g i j p) (h : mixed H i j v.val = Finsupp.single (u i) 1)
    (nz : (originalCOSHomCoordinates21 k H g i j p v) z ≠ 0) : z.val.val = u i := by
  have zv : v.val z.val ≠ 0 := nz
  have rd : (mixed H i j v.val) z.val.val = v.val z.val := Finsupp.mapDomain_apply Subtype.val_injective _ _
  by_contra ne
  exact zv (rd.symm.trans ((congrArg (fun f : Letters k A => f z.val.val) h).trans (Finsupp.single_eq_of_ne ne)))

private theorem actualPureWord_length21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i j : O) (p : ℤ) (s : List (O×ℤ)) (z : physicalChainTuple21 H g i j p s),
      (physicalChainWord21 H g i j p s z).length = s.length+1
  | _,_,_,[],_ => rfl
  | _,j,_,(t,q)::s,z => congrArg Nat.succ (actualPureWord_length21 H g j t q s z.2)

private theorem genuinePureSupport21 (H : Incidence A O) (g : A → ℤ) (u : O → A) :
    ∀ (i j : O) (p : ℤ) (s : List (O×ℤ)) (v : actualCOShomInputs21 k H g i j p s),
      actualCOSpureHasLiteralUnit21 k H g u i j p s v →
      ∀ z : physicalChainTuple21 H g i j p s, (physicalChainBasis21 k H g i j p s
        (actualCOSpureHomTensor21 k H g i j p s v)) z ≠ 0 → ∃ t, u t ∈ physicalChainWord21 H g i j p s z
  | i,_,_,[],v,h,z,nz => by
    have eq := trueSlotHit21 v z h nz
    exact ⟨i,List.mem_cons.mpr (Or.inl eq.symm)⟩
  | i,j,p,(t,q)::s,v,h,z,nz => by
    obtain ⟨a,b⟩ := z
    let L := originalCOSHomCoordinates21 k H g i j p
    let R := physicalChainBasis21 k H g j t q s
    let v' := actualCOSpureHomTensor21 k H g j t q s v.2
    change (_root_.finsuppTensorFinsupp' k _ _ ((TensorProduct.congr L R) (v.1 ⊗ₜ[k] v'))) (a,b) ≠ 0 at nz
    rw [TensorProduct.congr_tmul,_root_.finsuppTensorFinsupp'_apply_apply] at nz
    rcases h with hl | hr
    · have a' : L v.1 a ≠ 0 := fun zero => nz (by rw [zero,zero_mul])
      have eq := trueSlotHit21 v.1 a hl a'
      exact ⟨i,List.mem_cons.mpr (Or.inl eq.symm)⟩
    · have b' : R v' b ≠ 0 := fun zero => nz (by rw [zero,mul_zero])
      obtain ⟨t',hit⟩ := genuinePureSupport21 H g u j t q s v.2 hr b b'
      exact ⟨t',List.mem_cons_of_mem _ hit⟩

/-- Arbitrary ordinary homogeneous vectors in a literal supplied unit's
other slots. The conclusion is zero in the original graded Hom, not just
after a characteristic map, including when an unrelated Hom slot is empty. -/
theorem actualOrdinaryCOS_anyUnitSlot_mu_vanish21 (W : Objectwise H g u m) (i j : O)
    (p : ℤ) (s : List (O×ℤ)) (v : actualCOShomInputs21 k H g i j p s)
    (marked : actualCOSpureHasLiteralUnit21 k H g u i j p s v) (arity : s.length+1 ≠ 2) :
    actualOrdinaryCOS_mu_on_object_chain21 W i j p s (actualCOSpureHomTensor21 k H g i j p s v) = 0 := by
  let E := physicalChainBasis21 k H g i j p s
  let V := actualCOSpureHomTensor21 k H g i j p s v
  let T := (actualOrdinaryCOS_mu_on_object_chain21 W i j p s).comp E.symm.toLinearMap
  have atom (z : physicalChainTuple21 H g i j p s) (h : z ∈ (E V).support) : T (Finsupp.single z 1) = 0 := by
    obtain ⟨a,ha⟩ := genuinePureSupport21 H g u i j p s v marked z (Finsupp.mem_support_iff.mp h)
    have ne : (physicalChainWord21 H g i j p s z).length ≠ 2 := by rwa [actualPureWord_length21]
    apply Subtype.ext
    apply Finsupp.mapDomain_injective (f:=(Subtype.val : HomLabel H i (physicalChainEnd21 j s) → A)) Subtype.val_injective
    change mixed H i (physicalChainEnd21 j s)
      (actualOrdinaryCOS_mu_on_object_chain21 W i j p s (E.symm (Finsupp.single z 1))).val =
      mixed H i (physicalChainEnd21 j s) (0 : HomLabel H i (physicalChainEnd21 j s) →₀ k)
    rw [actualOrdinaryCOS_object_chain_atom21,W.vanish _ ⟨a,ha⟩ ne,smul_zero,map_zero]
  have sum : (∑ z ∈ (E V).support,Finsupp.single z ((E V) z)) = E V := Finsupp.sum_single _
  have final : T (E V) = 0 := by
    calc
      T (E V) = ∑ z ∈ (E V).support,T (Finsupp.single z ((E V) z)) :=
        (congrArg T sum.symm).trans (map_sum T _ _)
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        have sc : Finsupp.single z ((E V) z) = (E V) z • Finsupp.single z (1:k) := by simp
        rw [sc,map_smul,atom z hz,smul_zero]
  change actualOrdinaryCOS_mu_on_object_chain21 W i j p s (E.symm (E V)) = 0 at final
  simpa only [LinearEquiv.symm_apply_apply] using final

#print axioms actualCOS_literalUnit_meets_mark21
#print axioms actualOrdinaryCOS_anyUnitSlot_mu_vanish21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end