import HigherReconstruction.HR67SameFFiniteCechLocalInsertionInverse
import HigherReconstruction.HR67SameFFiniteCechLocalInsertSigns

/-! The actual local insertion in every positive degree on the
original sheaf Čech slots. On any row containing the distinguished
chart the signed primitive evaluates to the original cochain, without
using a cocycle equation. The inverse insertion on W is unchanged. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens) (n : ℕ)

local instance localPositiveRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (Opposite.op W))

local instance localPositiveSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (Opposite.op W)).isModule

def nativeSameFFiniteCechLocalPositiveValue
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1))
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    NativeSameFFiniteCechSheafSlotSections X W s :=
  if h : s.card = (n + 1) + 1 then x ⟨s, h⟩ else 0

theorem nativeSameFFiniteCechLocalPositiveValue_slot
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1))
    (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) :
    nativeSameFFiniteCechLocalPositiveValue X W n x q.val = x q := by
  unfold nativeSameFFiniteCechLocalPositiveValue
  rw [dif_pos q.property]

variable (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)

def nativeSameFFiniteCechLocalPositive
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1)) :
    Slots (NativeSameFFiniteCechSheafSlotSections X W) n :=
  fun s => if e ∈ s.val then 0 else
    sign (insert e s.val) e •
      (nativeSameFFiniteCechLocalInsertionEquiv X W e he s.val).symm
        (nativeSameFFiniteCechLocalPositiveValue X W n x (insert e s.val))

private theorem localPositive_insertRead
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1))
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)
    (h : insert e s = t) :
    nativeSameFFiniteCechLocalRestrict X W a
        ((nativeSameFFiniteCechLocalInsertionEquiv X W e he s).symm
          (nativeSameFFiniteCechLocalPositiveValue X W n x (insert e s))) =
      nativeSameFFiniteCechLocalPositiveValue X W n x t := by
  subst t
  exact (nativeSameFFiniteCechLocalInsertionEquiv X W e he s).apply_symm_apply _

theorem nativeSameFFiniteCechLocalPositive_delta_mem
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1))
    (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) (hq : e ∈ q.val) :
    delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) n
      (nativeSameFFiniteCechLocalPositive X W n e he x) q = x q := by
  let j₀ : Face q.val := ⟨e, hq⟩
  let b := nativeSameFFiniteCechLocalPositive X W n e he x
  let a (j : Face q.val) := Finset.erase_subset j.val q.val
  change (∑ j : Face q.val, sign q.val j.val •
      nativeSameFFiniteCechLocalRestrict X W (a j) (b (face q j))) = x q
  calc
    _ = sign q.val j₀.val • nativeSameFFiniteCechLocalRestrict X W (a j₀) (b (face q j₀)) := by
      apply Finset.sum_eq_single j₀
      · intro j _ hne
        have hn : e ≠ j.val := fun h => hne (Subtype.ext h.symm)
        have hmem : e ∈ (face q j).val := Finset.mem_erase.mpr ⟨hn, hq⟩
        change sign q.val j.val • nativeSameFFiniteCechLocalRestrict X W (a j)
          (nativeSameFFiniteCechLocalPositive X W n e he x (face q j)) = 0
        rw [nativeSameFFiniteCechLocalPositive, if_pos hmem, map_zero, smul_zero]
      · intro hn
        exact (hn (Finset.mem_univ j₀)).elim
    _ = _ := by
      let s := (face q j₀).val
      have hn : e ∉ s := q.val.notMem_erase e
      have hs : insert e s = q.val := Finset.insert_erase hq
      have hsign : sign (insert e s) e = sign q.val e := congrArg (fun u => sign u e) hs
      let a₀ : s ⊆ q.val := a j₀
      have hread :
          nativeSameFFiniteCechLocalRestrict X W (s := s) (t := q.val) a₀
            ((nativeSameFFiniteCechLocalInsertionEquiv X W e he s).symm
              (nativeSameFFiniteCechLocalPositiveValue X W n x (insert e s))) =
            nativeSameFFiniteCechLocalPositiveValue X W n x q.val :=
        localPositive_insertRead X W n e he x (s := s) (t := q.val) a₀ hs
      change sign q.val e • nativeSameFFiniteCechLocalRestrict X W (s := s) (t := q.val) a₀
        (if e ∈ s then 0 else sign (insert e s) e •
          (nativeSameFFiniteCechLocalInsertionEquiv X W e he s).symm
            (nativeSameFFiniteCechLocalPositiveValue X W n x (insert e s))) = x q
      rw [if_neg hn, map_zsmul, hread, hsign, smul_smul, hr67OriginalCechSign_square, one_smul]
      exact nativeSameFFiniteCechLocalPositiveValue_slot X W n x q

#print axioms nativeSameFFiniteCechLocalPositive_delta_mem
end HigherReconstruction.D5ActualAffine
end
