import HigherReconstruction.PaperJoins.Sec033ActualRelativeSourceTargetCompleteFilteredComplexes
import HigherReconstruction.PaperJoins.Sec033ActualRelativeOddFixedHKRAllPositiveTails

/-! Relative positive first Taylor coefficients of the *same* physical
maps assembled as actual cochain maps. All three target sides are
specified, and quasi is the original elementwise chain criterion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.DiagonalTower
open PolyComparison PolyComparison.Flow
open scoped Classical
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

def actualRelativeFirstEvenChain33 (_A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {r : ℤ} (hr : 1≤r) :
    Chain (Weight.relativeSourceComplex33 (k:=k) (I:=I) W r)
      (relativeTargetComplex33 P .even (W:ℤ) r) where
  app p := ((Cut.actualFirst P o W (p+1)).comp
    (Weight.relativeSourceTail33 (k:=k) (I:=I) W (p+1) r).subtype).codRestrict _
      (fun x => ⟨((Cut.actualFirst_quasi P o W).closed hr x.property.1).1,
        Cut.actualFirst_etaFree_balanced33 P o W hw (p+1) x.val
          (Weight.space_mono hr x.property.1) x.property.2⟩)
  comm p x := by
    rw [show (Weight.relativeSourceComplex33 (k:=k) (I:=I) W r).d p x=0 from rfl,map_zero]
    apply Subtype.ext
    exact ((Cut.actualFirst_quasi P o W).closed hr x.property.1).2

theorem actualRelativeFirstEvenQuasi33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {r : ℤ} (hr : 1≤r) :
    Quasi (actualRelativeFirstEvenChain33 A o P hw hr) := by
  constructor
  · intro n y hy
    have hc : dAt P .even (n+1+1) y.val=0 := congrArg Subtype.val hy
    obtain ⟨x,hx,he,t,ht,htb,eq⟩ := Cut.actual_relative_HKR_even_lift33 P o W hw hr
      y.property.1 y.property.2 hc
    refine ⟨⟨x,hx,he⟩,rfl,⟨t,?_,htb⟩,?_⟩
    · change t∈tail P .even (W:ℤ) r (n+1)
      have hp : n+1+1-1=n+1 := by omega
      simpa only [hp] using ht
    · apply Subtype.ext
      -- The sole degree transport is (n+1+1)-1=n+1.
      have hp : n+1+1-1=n+1 := by omega
      simpa only [hp] using eq
  · rintro n x _ ⟨w,hw'⟩
    have h : Cut.actualFirst P o W (n+1+1) x.val = dAt P .even (n+1+1-1) w.val := by
      have eq := congrArg Subtype.val hw'
      have hp : n+1+1-1=n+1 := by omega
      simpa only [hp] using eq.symm
    have hm : w.val∈tail P .even (W:ℤ) r (n+1+1-1) := by
      rw [show n+1+1-1=n+1 by omega]
      exact w.property.1
    have e := Cut.actual_relative_HKR_even_detect33 P o W hr x.property.1 hm h
    exact ⟨0,Subtype.ext e.symm⟩

def actualRelativeFirstOddChain33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {r : ℤ} (hr : 1≤r) :
    Chain (Weight.relativeSourceComplex33 (k:=k) (I:=I) W r)
      (relativeTargetComplex33 P .odd (W:ℤ) r) where
  app p := {
    toFun := fun x =>
      let h := actualRelativeOddFirst_properties33 A o P hw hr x.property.1 x.property.2
      ⟨actualRelativeOddFirst33 A o P hw (p+1) x.val,tail_include P h.1,h.2.1⟩
    map_add' := by
      intro x y
      let T := (Cubic.selected A o P).flow hw
      apply Subtype.ext
      exact (congrArg (originalSignedArityLift31 P 1)
        (Grid.first_add T (p+1) x.val y.val (Weight.space_mono hr x.property.1)
          (Weight.space_mono hr y.property.1))).trans (map_add _ _ _)
    map_smul' := by
      intro c x
      let T := (Cubic.selected A o P).flow hw
      apply Subtype.ext
      exact (congrArg (originalSignedArityLift31 P 1)
        (Grid.first_scale T (p+1) c x.val (Weight.space_mono hr x.property.1))).trans
          (map_smul _ _ _) }
  comm p x := by
    rw [show (Weight.relativeSourceComplex33 (k:=k) (I:=I) W r).d p x=0 from rfl,map_zero]
    apply Subtype.ext
    exact (actualRelativeOddFirst_properties33 A o P hw hr x.property.1 x.property.2).2.2.1

theorem actualRelativeFirstOddQuasi33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {r : ℤ} (hr : 1≤r) :
    Quasi (actualRelativeFirstOddChain33 A o P hw hr) := by
  constructor
  · intro n y hy
    have hc : dAt P .odd (n+1+1) y.val=0 := congrArg Subtype.val hy
    obtain ⟨x,hx,he,t,ht,htb,eq⟩ := actualRelativeOddFirst_lift33 A o P hw hr
      y.property.1 y.property.2 hc
    refine ⟨⟨x,hx,he⟩,rfl,⟨t,?_,htb⟩,?_⟩
    · change t∈tail P .odd (W:ℤ) r (n+1)
      have hp : n+1+1-1=n+1 := by omega
      simpa only [hp] using ht
    · apply Subtype.ext
      have hp : n+1+1-1=n+1 := by omega
      simpa only [hp] using eq
  · rintro n x _ ⟨w,hw'⟩
    have h : actualRelativeOddFirst33 A o P hw (n+1+1) x.val = dAt P .odd (n+1+1-1) w.val := by
      have eq := congrArg Subtype.val hw'
      have hp : n+1+1-1=n+1 := by omega
      simpa only [hp] using eq.symm
    have hm : w.val∈tail P .odd (W:ℤ) r (n+1+1-1) := by
      rw [show n+1+1-1=n+1 by omega]
      exact w.property.1
    have e := actualRelativeOddFirst_detect33 A o P hw hr x.property.1 x.property.2 hm h
    exact ⟨0,Subtype.ext e.symm⟩

#print axioms actualRelativeFirstEvenChain33
#print axioms actualRelativeFirstEvenQuasi33
#print axioms actualRelativeFirstOddChain33
#print axioms actualRelativeFirstOddQuasi33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
