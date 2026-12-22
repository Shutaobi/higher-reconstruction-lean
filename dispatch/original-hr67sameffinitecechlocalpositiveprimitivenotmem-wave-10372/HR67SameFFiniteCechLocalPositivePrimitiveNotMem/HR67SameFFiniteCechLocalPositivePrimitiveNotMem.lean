import HigherReconstruction.HR67SameFFiniteCechLocalPositivePrimitive
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! The local primitive on every original row omitting the
distinguished chart. Use its cocycle equation on exactly the inserted
original support and the unrestricted-degree insertion sign exchange.
This preserves actual local sections and does not assert global vanishing. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens) (n : ℕ)

local instance localHigherRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (Opposite.op W))

local instance localHigherSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (Opposite.op W)).isModule

private theorem localPositiveValue_restrict_support
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1))
    {s s' T : Finset (Fin (nativeSameFFiniteAffineSize X))}
    (a : s ⊆ T) (b : s' ⊆ T) (h : s = s') :
    nativeSameFFiniteCechLocalRestrict X W a (nativeSameFFiniteCechLocalPositiveValue X W n x s) =
      nativeSameFFiniteCechLocalRestrict X W b (nativeSameFFiniteCechLocalPositiveValue X W n x s') := by
  subst s'
  rfl

theorem nativeSameFFiniteCechLocalPositive_delta_notMem
    (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1))
    (hx : ∀ t : Intersection (nativeSameFFiniteAffineSize X) ((n + 1) + 1),
      delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) (n + 1) x t = 0)
    (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) (hq : e ∉ q.val) :
    delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) n
      (nativeSameFFiniteCechLocalPositive X W n e he x) q = x q := by
  let T := insert e q.val
  let t : Intersection (nativeSameFFiniteAffineSize X) ((n + 1) + 1) :=
    ⟨T, by
      change (insert e q.val).card = ((n + 1) + 1) + 1
      rw [Finset.card_insert_of_notMem hq, q.property]⟩
  let j₀ : Face T := ⟨e, Finset.mem_insert_self e q.val⟩
  let j₁ (j : Face q.val) : Face T := ⟨j.val, Finset.mem_insert_of_mem j.property⟩
  let E := nativeSameFFiniteCechLocalInsertionEquiv X W e he q.val
  let R (s : Finset (Fin (nativeSameFFiniteAffineSize X))) (a : s ⊆ T) :
      NativeSameFFiniteCechSheafSlotSections X W T :=
    nativeSameFFiniteCechLocalRestrict X W a (nativeSameFFiniteCechLocalPositiveValue X W n x s)
  let F (j : Face T) : NativeSameFFiniteCechSheafSlotSections X W T :=
    sign T j.val • nativeSameFFiniteCechLocalRestrict X W (Finset.erase_subset j.val T) (x (face t j))
  let B (j : Face q.val) : NativeSameFFiniteCechSheafSlotSections X W q.val :=
    sign q.val j.val • nativeSameFFiniteCechLocalRestrict X W (Finset.erase_subset j.val q.val)
      (nativeSameFFiniteCechLocalPositive X W n e he x (face q j))
  have hRead (j : Face T) :
      F j = sign T j.val • R (T.erase j.val) (Finset.erase_subset j.val T) := by
    exact congrArg
      (fun z : NativeSameFFiniteCechSheafSlotSections X W (T.erase j.val) =>
        sign T j.val • nativeSameFFiniteCechLocalRestrict X W (Finset.erase_subset j.val T) z)
      (nativeSameFFiniteCechLocalPositiveValue_slot X W n x (face t j)).symm
  have hSum : F j₀ + (∑ j : Face q.val, F (j₁ j)) = 0 := by
    calc
      _ = ∑ j : Face T, F j := by
        let D : Face T ≃ Option (Face q.val) := Finset.subtypeInsertEquivOption hq
        symm
        calc
          _ = ∑ j : Option (Face q.val), F (D.symm j) :=
            Fintype.sum_equiv D F (fun j => F (D.symm j)) (fun j =>
              congrArg F (D.symm_apply_apply j).symm)
          _ = _ := Fintype.sum_option (fun j : Option (Face q.val) => F (D.symm j))
      _ = 0 := hx t
  have hTail : (∑ j : Face q.val, F (j₁ j)) = -F j₀ := by
    calc
      _ = -F j₀ + (F j₀ + ∑ j : Face q.val, F (j₁ j)) := by
        rw [← add_assoc, neg_add_cancel, zero_add]
      _ = _ := by rw [hSum, add_zero]
  have hHead : F j₀ = sign T e • E (x q) := by
    calc
      _ = sign T e • R (T.erase e) (Finset.erase_subset e T) := hRead j₀
      _ = sign T e • R q.val (Finset.subset_insert e q.val) :=
        congrArg (fun z : NativeSameFFiniteCechSheafSlotSections X W T => sign T e • z)
          (localPositiveValue_restrict_support X W n x (Finset.erase_subset e T)
            (Finset.subset_insert e q.val) (hr67LocalInsertion_erase_self q.val e hq))
      _ = _ := by
        change sign T e • nativeSameFFiniteCechLocalRestrict X W (Finset.subset_insert e q.val)
          (nativeSameFFiniteCechLocalPositiveValue X W n x q.val) = _
        rw [nativeSameFFiniteCechLocalPositiveValue_slot X W n x q]
        rfl
  have hFace (j : Face q.val) : E (B j) = (-(sign T e)) • F (j₁ j) := by
    let s := (face q j).val
    let a : s ⊆ q.val := Finset.erase_subset j.val q.val
    let b : insert e s ⊆ T := Finset.insert_subset_insert e a
    let Es := nativeSameFFiniteCechLocalInsertionEquiv X W e he s
    let v := nativeSameFFiniteCechLocalPositiveValue X W n x (insert e s)
    have hj : e ≠ j.val := fun h =>
      hq (Eq.mp (congrArg (fun i : Fin (nativeSameFFiniteAffineSize X) => i ∈ q.val) h.symm) j.property)
    have hs : e ∉ s := fun h => hq (Finset.mem_erase.mp h).2
    have hNat : E (nativeSameFFiniteCechLocalRestrict X W a (Es.symm v)) =
        R (insert e s) b := by
      have h := nativeSameFFiniteCechLocalInsertionInverse_natural X W e he a v
      exact (congrArg (fun z : NativeSameFFiniteCechSheafSlotSections X W q.val => E z) h).trans
        (E.apply_symm_apply (R (insert e s) b))
    have hSrc : R (insert e s) b = R (T.erase j.val) (Finset.erase_subset j.val T) :=
      localPositiveValue_restrict_support X W n x b (Finset.erase_subset j.val T)
        (hr67LocalInsertion_erase_other q.val e j.val hj).symm
    have hOne : nativeSameFFiniteCechLocalPositive X W n e he x (face q j) =
        sign (insert e s) e • Es.symm v := if_neg hs
    have hSign : sign q.val j.val * sign (insert e s) e = -(sign T e * sign T j.val) :=
      hr67LocalInsertion_sign_exchange q.val e j.val hq j.property
    change E (sign q.val j.val • nativeSameFFiniteCechLocalRestrict X W a
      (nativeSameFFiniteCechLocalPositive X W n e he x (face q j))) = _
    calc
      _ = (sign q.val j.val * sign (insert e s) e) •
          E (nativeSameFFiniteCechLocalRestrict X W a (Es.symm v)) := by
        rw [hOne, map_zsmul, map_zsmul, map_zsmul, smul_smul]
      _ = (-(sign T e * sign T j.val)) • R (T.erase j.val) (Finset.erase_subset j.val T) := by
        rw [hNat, hSrc, hSign]
      _ = (-(sign T e)) • (sign T j.val • R (T.erase j.val) (Finset.erase_subset j.val T)) := by
        rw [smul_smul, neg_mul]
      _ = _ := congrArg (fun z : NativeSameFFiniteCechSheafSlotSections X W T => (-(sign T e)) • z)
        (hRead (j₁ j)).symm
  apply E.injective
  change E (∑ j : Face q.val, B j) = E (x q)
  calc
    _ = ∑ j : Face q.val, E (B j) := map_sum E _ _
    _ = ∑ j : Face q.val, (-(sign T e)) • F (j₁ j) :=
      Finset.sum_congr rfl (fun j _ => hFace j)
    _ = (-(sign T e)) • (∑ j : Face q.val, F (j₁ j)) := Finset.smul_sum.symm
    _ = _ := by
      rw [hTail, hHead, smul_neg, neg_smul, neg_neg, smul_smul,
        hr67OriginalCechSign_square T e, one_smul]

#print axioms nativeSameFFiniteCechLocalPositive_delta_notMem
end HigherReconstruction.D5ActualAffine
end
