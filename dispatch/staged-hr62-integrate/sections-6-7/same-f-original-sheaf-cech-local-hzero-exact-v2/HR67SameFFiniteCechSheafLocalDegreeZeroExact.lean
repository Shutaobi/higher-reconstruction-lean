import HigherReconstruction.HR67SameFFiniteCechLocalInsertion
import HigherReconstruction.HR67SameFFiniteCechLocalInsertSigns
import HigherReconstruction.HR67SameFFiniteStructureCechSheafSignedEvaluation
import HigherReconstruction.HR67SameFFiniteStructureCechSheafEvalTupleIso
import HigherReconstruction.HR67SameFFiniteStructureCechAugmentedShort

/-! Initial exactness on a window contained in one of the actual
original charts. A degree-zero cycle vanishing at that chart has zero
in all its actual singleton slots, by the pair rows and the actual
insertion restriction. The evaluated sheaf product then gives a local
lift against the original augmentation. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens)

local instance localZeroRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (op W))

local instance localZeroSlot (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule

theorem nativeSameFFiniteCechLocalDegreeZero_coordinates_zero
    (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)
    (x : Slots (NativeSameFFiniteCechSheafSlotSections X W) 0)
    (hx : ∀ q, delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) 0 x q = 0)
    (hxe : x (nativeActualCechZeroSlot e) = 0)
    (s : Intersection (nativeSameFFiniteAffineSize X) 0) : x s = 0 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property
  have hsi : s = nativeActualCechZeroSlot i := Subtype.ext hi
  rw [hsi]
  by_cases hie : i = e
  · subst i
    exact hxe
  have hei : e ≠ i := fun h => hie h.symm
  let q : Intersection (nativeSameFFiniteAffineSize X) 1 := ⟨{e,i}, Finset.card_pair hei⟩
  let jₑ : Face q.val := ⟨e, Finset.mem_insert_self e {i}⟩
  let jᵢ : Face q.val := ⟨i, Finset.mem_insert_of_mem (Finset.mem_singleton_self i)⟩
  have hface_i : face q jₑ = nativeActualCechZeroSlot i := by
    apply Subtype.ext
    change (insert e ({i} : Finset (Fin (nativeSameFFiniteAffineSize X)))).erase e = {i}
    exact hr67LocalInsertion_erase_self {i} e (fun h => hei (Finset.mem_singleton.mp h))
  have hface_e : face q jᵢ = nativeActualCechZeroSlot e := by
    apply Subtype.ext
    change (insert e ({i} : Finset (Fin (nativeSameFFiniteAffineSize X)))).erase i = {e}
    simpa using hr67LocalInsertion_erase_other {i} e i hei
  let D := nativeSameFFiniteCechSheafSectionRestrictions X W
  let F (j : Face q.val) : NativeSameFFiniteCechSheafSlotSections X W q.val :=
    sign q.val j.val • D q.val j (x (face q j))
  have hSum : (∑ j : Face q.val, F j) = 0 := by
    have h := hx q
    rw [delta_apply] at h
    exact h
  have hOne : (∑ j : Face q.val, F j) = F jₑ := by
    apply Finset.sum_eq_single jₑ
    · intro j _ hj
      have hh : j.val ≠ e := fun h => hj (Subtype.ext h)
      have hm : j.val ∈ ({e,i} : Finset (Fin (nativeSameFFiniteAffineSize X))) := j.property
      have hji : j = jᵢ := Subtype.ext (Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left hh))
      subst j
      have hz : x (face q jᵢ) = 0 := by rw [hface_e]; exact hxe
      change sign q.val jᵢ.val • D q.val jᵢ (x (face q jᵢ)) = 0
      rw [hz, map_zero, smul_zero]
    · intro h
      exact (h (Finset.mem_univ jₑ)).elim
  have hTerm : F jₑ = 0 := hOne.symm.trans hSum
  have hz : D q.val jₑ (x (face q jₑ)) = 0 := by
    let z := D q.val jₑ (x (face q jₑ))
    change z = 0
    calc
      _ = (1 : ℤ) • z := (one_smul ℤ z).symm
      _ = (sign q.val e * sign q.val e) • z := by rw [hr67OriginalCechSign_square]
      _ = sign q.val e • F jₑ := (smul_smul (sign q.val e) (sign q.val e) z).symm
      _ = _ := by rw [hTerm, smul_zero]
  let v := (face q jₑ).val
  have hq : insert e v = q.val := Finset.insert_erase jₑ.property
  have hcut : W ⊓ nativeSameFFiniteCechStructureSlotOpen X v ≤
      nativeSameFFiniteCechStructureSlotOpen X q.val := by
    rw [← hq, nativeSameFFiniteCechStructureSlotOpen_insert]
    exact le_inf ((inf_le_left : W ⊓ nativeSameFFiniteCechStructureSlotOpen X v ≤ W).trans he)
      inf_le_right
  have hj : Function.Injective (D q.val jₑ) :=
    (nativeSameFFiniteCechStructureSlotRestriction_app_bijective_of_cut X W
      (Finset.erase_subset jₑ.val q.val) hcut).1
  have hz' : x (face q jₑ) = 0 := hj (hz.trans (map_zero (D q.val jₑ)).symm)
  exact Eq.ndrec (motive := fun t : Intersection (nativeSameFFiniteAffineSize X) 0 => x t = 0)
    hz' hface_i

theorem nativeSameFFiniteCechSheafLocalDegreeZeroExact
    (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)
    (z : chartSections W (nativeSameFFiniteStructureCechSheafCochains X 0))
    (hz : ((nativeSameFFiniteStructureCechSheafDifferential X 0).val.app (op W)).hom z = 0) :
    ∃ y : chartSections W (nativeStructureModule X),
      ((nativeSameFFiniteStructureCechSheafAugmentation X).val.app (op W)).hom y = z := by
  let E := nativeSameFFiniteCechSheafEvalTupleIso X W 0
  let O := nativeStructureModule X
  let A := nativeSameFFiniteStructureCechSheafAugmentation X
  let d := nativeSameFFiniteStructureCechSheafDifferential X 0
  let A_W := (A.val.app (op W)).hom
  let d_W := (d.val.app (op W)).hom
  let s := nativeActualCechZeroSlot e
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  let q := nativeSameFFiniteStructureCechSheafProj X 0 s
  have hU : W ≤ U.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    change W ≤ nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (nativeActualCechZeroSlot e)
    rw [nativeActualCechZeroOpen_mk]
    exact he
  letI : IsIso (U.ι.app W) := U.ι.isIso_app W hU
  have surj : Function.Surjective (U.ι.app W).hom :=
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (U.ι.app W)).2
  obtain ⟨y, hy⟩ := surj ((q.val.app (op W)).hom z)
  have read : (q.val.app (op W)).hom (A_W y) = (U.ι.app W).hom y :=
    congrArg (fun m : O ⟶ nativeSameFFiniteStructureCechSheafFamily X 0 s =>
      (m.val.app (op W)).hom y) (nativeSameFFiniteStructureCechSheafAugmentation_proj X s)
  let C_W := (nativeSameFFiniteStructureCechSheafCochains X 0).val.obj (op W)
  letI : AddCommGroup (C_W : Type u) := C_W.isAddCommGroup
  let z₀ : C_W := z
  let a₀ : C_W := A_W y
  let v : C_W := z₀ - a₀
  let v' := nativeSameFFiniteCechSheafSectionCoordinates X W 0 v
  have ha : d_W (A_W y) = 0 := congrArg
    (fun m : O ⟶ nativeSameFFiniteStructureCechSheafCochains X 1 => (m.val.app (op W)).hom y)
    (nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X)
  have hv : d_W v = 0 := by
    change d_W (z₀ - a₀) = 0
    change d_W z₀ = 0 at hz
    rw [map_sub, hz, ha, sub_zero]
  have hvs : v' s = 0 := by
    change (q.val.app (op W)).hom (z₀ - a₀) = 0
    rw [map_sub, read, hy, sub_self]
  have hcycle (p : Intersection (nativeSameFFiniteAffineSize X) 1) :
      delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) 0 v' p = 0 := by
    rw [← nativeSameFFiniteCechSheafSectionCoordinates_delta X W 0 v p]
    change ((nativeSameFFiniteStructureCechSheafProj X 1 p).val.app (op W)).hom (d_W v) = _
    rw [hv, map_zero]
  have hV : E.hom.hom v = 0 := by
    funext r
    exact (nativeSameFFiniteCechSheafEvalTupleIso_apply X W 0 v r).trans
      (nativeSameFFiniteCechLocalDegreeZero_coordinates_zero X W e he v' hcycle hvs r)
  have hI : Function.Injective E.hom.hom :=
    (ConcreteCategory.bijective_of_isIso (C := ModuleCat.{u} (X.ringCatSheaf.val.obj (op W))) E.hom).1
  have hzero : z₀ - a₀ = 0 := hI (hV.trans (map_zero E.hom.hom).symm)
  exact ⟨y, (sub_eq_zero.mp hzero).symm⟩

#print axioms nativeSameFFiniteCechLocalDegreeZero_coordinates_zero
#print axioms nativeSameFFiniteCechSheafLocalDegreeZeroExact
end HigherReconstruction.D5ActualAffine
end
