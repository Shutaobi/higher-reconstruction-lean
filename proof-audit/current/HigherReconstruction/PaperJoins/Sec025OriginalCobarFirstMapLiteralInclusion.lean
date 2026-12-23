import HigherReconstruction.PaperJoins.Sec025COSOriginalHomRowsStrictUnits
import HigherReconstruction.PaperJoins.Sec025COSSingleLiteratureFirstCohomology

/-! The native first component is precisely the value of the actual length-one
inclusion on EVERY vector in an original Hom block. Neither chain law nor any
quasi-isomorphism is used to identify these linear maps. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalEnriched DiagonalClasses
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem slotDeg21 {i j : O} {n : ℤ} (a : PhysicalSourceSlot21 H g i j n) :
    degree g [a.val.val]+1=n := by
  have h : g a.val.val=n-1 := a.property
  rw [show degree g [a.val.val] = g a.val.val by simp [degree],h]
  omega

/-- Literal unary COS inclusion on an original homogeneous basis slot. -/
def originalCobarUnaryAtom21 (W : Objectwise H g u m) (i j : O) (n : ℤ)
    (a : PhysicalSourceSlot21 H g i j n) : originalCobarSlice21 W i j n := by
  let hp : H.Path i j [a.val.val] := .cons a.val.property.1 a.val.property.2 (.nil j)
  let ne : [a.val.val] ≠ [] := List.cons_ne_nil _ _
  refine ⟨cls W (block [a.val.val] hp ne),?_⟩
  have mem := (actualUOneBlockInDegree21 W [a.val.val] hp ne).property
  let φ : ℤ → Prop := fun t => cls W (block [a.val.val] hp ne) ∈ originalCobarSlice21 W i j t
  exact Eq.mp (congrArg φ (slotDeg21 a)) mem

def originalCobarUnaryInclusion21 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    (zeroCode k (labels H g i j)).X n →ₗ[k] originalCobarSlice21 W i j n :=
  (Finsupp.linearCombination k (originalCobarUnaryAtom21 W i j n)).comp
    (originalCOSHomCoordinates21 k H g i j n).toLinearMap

private theorem nativeFirstAtom21 (W : Objectwise H g u m) (i j : O) (n : ℤ)
    (a : PhysicalSourceSlot21 H g i j n) :
    firstMap (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) i j n
      ((originalCOSHomCoordinates21 k H g i j n).symm (Finsupp.single a 1))
      = originalCobarUnaryAtom21 W i j n a := by
  let D := originalCobarChosenGrid21 W
  let f := originalCobarHomRows21 W
  let v := (originalCOSHomCoordinates21 k H g i j n).symm (Finsupp.single a (1:k))
  have hv : v.val = Finsupp.single a.val (1:k) := Finsupp.supportedEquivFinsupp_symm_single (R:=k)
    {b : HomLabel H i j | labels H g i j b = n-1} a (1:k)
  have hp : H.Path i j [a.val.val] := .cons a.val.property.1 a.val.property.2 (.nil j)
  have ne : [a.val.val] ≠ [] := List.cons_ne_nil _ _
  have harmonize {t l : ℤ} (h : t=l)
      (x : originalCobarSlice21 W i j t) (y : originalCobarSlice21 W i j l)
      (same : x.val=y.val) : D.put i j t x = D.put i j l y := by
    subst l
    exact congrArg (D.put i j t) (Subtype.ext same)
  change D.read i j n (unary (encode D f) (mixed H i j v.val)) = _
  rw [hv,mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single,encode_on D f hp ne]
  have eq := harmonize (slotDeg21 a) (f [a.val.val] i j hp ne) (originalCobarUnaryAtom21 W i j n a) rfl
  exact (congrArg (D.read i j n) eq).trans (D.read_put i j n _)

theorem originalCobarFirstMap_eq_inclusion21 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    firstMap (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) i j n =
      originalCobarUnaryInclusion21 W i j n := by
  let e := originalCOSHomCoordinates21 k H g i j n
  let L := firstMap (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) i j n
  let R := originalCobarUnaryInclusion21 W i j n
  have h : L.comp e.symm.toLinearMap = R.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a c
    have one : L (e.symm (Finsupp.single a (1:k))) = R (e.symm (Finsupp.single a 1)) := by
      change L (e.symm _) = Finsupp.linearCombination k (originalCobarUnaryAtom21 W i j n)
        (e (e.symm (Finsupp.single a 1)))
      rw [LinearEquiv.apply_symm_apply,Finsupp.linearCombination_single,one_smul]
      exact nativeFirstAtom21 W i j n a
    have hc : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
    rw [hc]
    simpa only [LinearMap.comp_apply,map_smul] using congrArg (fun z => c • z) one
  apply LinearMap.ext
  intro x
  exact (congrArg L (e.symm_apply_apply x)).symm.trans
    ((DFunLike.congr_fun h (e x)).trans (congrArg R (e.symm_apply_apply x)))

#print axioms originalCobarUnaryAtom21
#print axioms originalCobarFirstMap_eq_inclusion21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end