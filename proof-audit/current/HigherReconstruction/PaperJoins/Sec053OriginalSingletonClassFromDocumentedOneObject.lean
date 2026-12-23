import HigherReconstruction.PaperJoins.Sec053OriginalSingletonSlotToTop
import HigherReconstruction.PaperJoins.Sec053SameOriginalQNegativeQBoundaries
import HigherReconstruction.PaperJoins.Sec025COSFirstCohomologyOfDocumentedInclusion
import HigherReconstruction.HHCOSInput

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectSourceSlot

open BarTriangular HHBarMap DiagonalTower
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open HigherReconstruction.HHPrimitive.COS.OneObjectCobarSigns

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a]=0)
private abbrev pt : PUnit.{1} := PUnit.unit
private abbrev W := OneNativeObject.objectwise M hm
private abbrev weights := originalCobarSlice21 (W M hm) pt pt
private abbrev differential := originalCobarQuotD21 (W M hm) pt pt
private abbrev first (q : ℤ) := firstMap (originalCobarChosenGrid21 (W M hm))
  (originalCobarHomRows21 (W M hm)) pt pt (q+1)

def nativeSingletonCycle53 (q : ℤ) : Top k M.g q →ₗ[k]
    DGSide.At.cycles (weights M hm) (-(differential M hm)) (q+1) :=
  (physicalTopRead53 M hm q).codRestrict _ (by
    intro x
    let E := sourceSlotToTop53 k M.g q
    let a := E.symm x
    have eq : (first M hm q a).val = physicalTopRead53 M hm q x :=
      (LinearMap.congr_fun (nativeFirst_eq_actualTopRead53 M hm q) a).trans
        (congrArg (physicalTopRead53 M hm q) (E.apply_symm_apply x))
    have closed : (originalCobarCochain21 (W M hm) pt pt).d (q+1) (first M hm q a) = 0 :=
      first_closed (originalCobarChosenGrid21 (W M hm)) (originalCobarHomRows21 (W M hm))
        (W M hm) (originalCobarUniversal_Rows39 (W M hm)) pt pt (q+1) a
    rw [← eq]
    exact ⟨(first M hm q a).property, (signedCobarClosed_iff53 (W M hm) pt (q+1) _).mpr closed⟩)

def nativeSingletonClass53 (q : ℤ) : Top k M.g q →ₗ[k]
    DGSide.At.H (weights M hm) (-(differential M hm)) (q+1) :=
  (DGSide.At.boundaries (weights M hm) (-(differential M hm)) (q+1)).mkQ.comp
    (nativeSingletonCycle53 M hm q)

/-- Just COS Prop.3.5 on the concrete documented singleton, at the one
and only ordered pair of objects. No native Quasi or native H map is an input. -/
abbrev LiteratureAtThePoint53 := ∀ n : ℤ, Function.Bijective
  ((DiagonalClasses.cls (actualCOSDocumentedCochain39 (W M hm) pt pt) n).comp
    (documentedSingletonCycles39 (W M hm) pt pt n))

theorem nativeSingletonClass_bijective53 (literature : LiteratureAtThePoint53 M hm) (q : ℤ) :
    Function.Bijective (nativeSingletonClass53 M hm q) := by
  let V := W M hm
  let E := sourceSlotToTop53 k M.g q
  let read := physicalTopRead53 M hm q
  let F := first M hm q
  let C := originalCobarCochain21 V pt pt
  let d := differential M hm
  let r := nativeSingletonCycle53 M hm q
  let K := DGSide.At.boundaries (weights M hm) (-d) (q+1)
  have same (a : (zeroCode k (labels (OneNativeObject.incidence J) M.g pt pt)).X (q+1)) :
      (F a).val = read (E a) :=
    LinearMap.congr_fun (nativeFirst_eq_actualTopRead53 M hm q) a
  have lit : ∀ i j : PUnit.{1}, ∀ n, Function.Bijective
      ((DiagonalClasses.cls (actualCOSDocumentedCochain39 V i j) n).comp (documentedSingletonCycles39 V i j n)) := by
    intro i j
    cases i
    cases j
    exact literature
  let packet := originalCobarUnitDataFromCitedCohomology39 V lit
  have native := packet.quasi pt pt
  constructor
  · intro x y eq
    have hz : nativeSingletonClass53 M hm q (x-y) = 0 := by rw [map_sub,eq,sub_self]
    have bz := (signedCobarClass_zero_iff53 V pt q (r (x-y))).mp hz
    obtain ⟨z,zv⟩ := bz
    let a := E.symm (x-y)
    have readA : (F a).val = read (x-y) :=
      (same a).trans (congrArg read (E.apply_symm_apply (x-y)))
    have edge : C.d q z = F a := by
      apply Subtype.ext
      exact (congrArg Subtype.val zv).trans readA.symm
    obtain ⟨v,hv⟩ := native.detect q a rfl ⟨z,edge⟩
    have az : a = 0 := hv.symm
    exact sub_eq_zero.mp ((E.apply_symm_apply (x-y)).symm.trans
      ((congrArg E az).trans (map_zero E)))
  · intro h
    obtain ⟨y,rfl⟩ := K.mkQ_surjective h
    let v : weights M hm (q+1) := ⟨y.val,y.property.1⟩
    have close : C.d (q+1) v = 0 :=
      (signedCobarClosed_iff53 V pt (q+1) v).mp y.property.2
    obtain ⟨a,_,z,eq⟩ := native.lift q v close
    refine ⟨E a, sub_eq_zero.mp ?_⟩
    change K.mkQ (r (E a)) - K.mkQ y = 0
    rw [← map_sub]
    apply (signedCobarClass_zero_iff53 V pt q (r (E a)-y)).mpr
    refine ⟨-z,Subtype.ext ?_⟩
    have onValues : (F a).val + d z.val = y.val := congrArg Subtype.val eq
    have zy : read (E a) + d z.val = y.val :=
      (congrArg (fun t => t + d z.val) (same a).symm).trans onValues
    change d (-z.val) = read (E a) - y.val
    rw [map_neg, ← zy]
    abel

#print axioms nativeSingletonCycle53
#print axioms nativeSingletonClass_bijective53
end HigherReconstruction.HHPrimitive.COS.OneObjectSourceSlot
end