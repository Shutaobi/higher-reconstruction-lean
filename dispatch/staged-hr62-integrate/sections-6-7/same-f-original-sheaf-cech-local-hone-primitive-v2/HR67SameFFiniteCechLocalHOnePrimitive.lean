import HigherReconstruction.HR67SameFFiniteCechLocalInsertionInverse
import HigherReconstruction.HR67SameFFiniteCechLocalInsertSigns

/-! The actual degree-one insertion contraction on the original sheaf
Čech slots, evaluated on W inside the given original chart. On a pair
containing that chart the boundary formula already holds for every
cochain. Pairs omitting it additionally use the cocycle equation on
the inserted triple. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens)

local instance localHOneRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (Opposite.op W))

local instance localHOneSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (Opposite.op W)).isModule

def nativeSameFFiniteCechLocalOneValue
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) 1)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    NativeSameFFiniteCechSheafSlotSections X W s :=
  if h : s.card = 2 then x ⟨s, h⟩ else 0

theorem nativeSameFFiniteCechLocalOneValue_slot
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) 1)
    (q : Intersection (nativeSameFFiniteAffineSize X) 1) :
    nativeSameFFiniteCechLocalOneValue X W x q.val = x q := by
  unfold nativeSameFFiniteCechLocalOneValue
  rw [dif_pos q.property]

variable (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)

def nativeSameFFiniteCechLocalHOne
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) 1) :
    Slots (NativeSameFFiniteCechSheafSlotSections X W) 0 :=
  fun s => if e ∈ s.val then 0 else
    sign (insert e s.val) e •
      (nativeSameFFiniteCechLocalInsertionEquiv X W e he s.val).symm
        (nativeSameFFiniteCechLocalOneValue X W x (insert e s.val))

private theorem localHOne_insertRead
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) 1)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)
    (h : insert e s = t) :
    nativeSameFFiniteCechLocalRestrict X W a
        ((nativeSameFFiniteCechLocalInsertionEquiv X W e he s).symm
          (nativeSameFFiniteCechLocalOneValue X W x (insert e s))) =
      nativeSameFFiniteCechLocalOneValue X W x t := by
  subst t
  exact (nativeSameFFiniteCechLocalInsertionEquiv X W e he s).apply_symm_apply _

theorem nativeSameFFiniteCechLocalHOne_delta_pair_mem
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) 1)
    (q : Intersection (nativeSameFFiniteAffineSize X) 1) (hq : e ∈ q.val) :
    delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) 0
      (nativeSameFFiniteCechLocalHOne X W e he x) q = x q := by
  let j₀ : Face q.val := ⟨e, hq⟩
  let b := nativeSameFFiniteCechLocalHOne X W e he x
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
          (nativeSameFFiniteCechLocalHOne X W e he x (face q j)) = 0
        rw [nativeSameFFiniteCechLocalHOne, if_pos hmem, map_zero, smul_zero]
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
              (nativeSameFFiniteCechLocalOneValue X W x (insert e s))) =
            nativeSameFFiniteCechLocalOneValue X W x q.val :=
        localHOne_insertRead X W e he x (s := s) (t := q.val) a₀ hs
      change sign q.val e • nativeSameFFiniteCechLocalRestrict X W (s := s) (t := q.val) a₀
        (if e ∈ s then 0 else sign (insert e s) e •
          (nativeSameFFiniteCechLocalInsertionEquiv X W e he s).symm
            (nativeSameFFiniteCechLocalOneValue X W x (insert e s))) = x q
      rw [if_neg hn, map_zsmul, hread, hsign, smul_smul, hr67OriginalCechSign_square, one_smul]
      exact nativeSameFFiniteCechLocalOneValue_slot X W x q

#print axioms nativeSameFFiniteCechLocalHOne_delta_pair_mem
end HigherReconstruction.D5ActualAffine
end
