import D5ActualOriginalOldWirePolarisationWindows

/-! Read the very same standard coordinates on the genuine
two preimage charts and their common window. On that common
window the left coordinate is t, and the right one is t⁻¹. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]
local instance oldWirePolarCoordinateRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)
local notation "S" => HROriginalWireBase.Surface K
local notation "Γ₀" X => Scheme.Γ.obj (op X)

private abbrev lineAffineCoordinate : Γ₀ (lineAffine S) :=
  (Scheme.ΓSpecIso (CommRingCat.of (LineAffineRing S))).inv.hom (lineX S)

def originalOldWirePolarisationChartCoordinate (j : Option (Fin 4)) (b : Bool) :
    Γ₀ (OriginalOldWirePolarisationChart K j b) :=
  (originalOldWirePolarisationChartLine K j b).appTop.hom (lineAffineCoordinate K)

def originalOldWirePolarisationOverlapScalar (j : Option (Fin 4)) :
    LineCommonRing S →+* Γ₀ (OriginalOldWirePolarisationOverlap K j) :=
  (originalOldWirePolarisationOverlapLine K j).appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing S))).inv.hom

private theorem lineAffineCoordinate_pull (b : Bool) :
    (originalOldWirePolarisationOverlapLeg K b).appTop.hom (lineAffineCoordinate K) =
      (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing S))).inv.hom
        (if b then lineCommonInv S else lineCommonRead S (lineX S)) := by
  cases b
  · let q : CommRingCat.of (LineAffineRing S) ⟶ CommRingCat.of (LineCommonRing S) :=
      CommRingCat.ofHom (lineCommonRead S)
    exact congrArg (fun h : CommRingCat.of (LineAffineRing S) ⟶ Γ₀ (lineCommon S) =>
      h.hom (lineX S)) (Scheme.ΓSpecIso_inv_naturality q).symm
  · let q : CommRingCat.of (LineAffineRing S) ⟶ CommRingCat.of (LineCommonRing S) :=
      CommRingCat.ofHom (lineOtherRead S)
    have h := congrArg (fun h : CommRingCat.of (LineAffineRing S) ⟶ Γ₀ (lineCommon S) =>
      h.hom (lineX S)) (Scheme.ΓSpecIso_inv_naturality q).symm
    exact h.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing S))).inv.hom
      (lineOtherRead_x S))

theorem originalOldWirePolarisationChartCoordinate_toOverlap (j : Option (Fin 4)) (b : Bool) :
    (originalOldWirePolarisationOverlapToChart K j b).appTop.hom
        (originalOldWirePolarisationChartCoordinate K j b) =
      originalOldWirePolarisationOverlapScalar K j
        (if b then lineCommonInv S else lineCommonRead S (lineX S)) := by
  let a := originalOldWirePolarisationOverlapToChart K j b
  let x := originalOldWirePolarisationChartLine K j b
  let y := originalOldWirePolarisationOverlapLine K j
  let e := originalOldWirePolarisationOverlapLeg K b
  have h : (a ≫ x).appTop = (y ≫ e).appTop := congrArg
    (fun f : OriginalOldWirePolarisationOverlap K j ⟶ lineAffine S => f.appTop)
    (originalOldWirePolarisationOverlapToChart_reads_line K j b)
  rw [Scheme.comp_appTop, Scheme.comp_appTop] at h
  calc
    _ = y.appTop.hom (e.appTop.hom (lineAffineCoordinate K)) :=
      congrArg (fun g : Γ₀ (lineAffine S) ⟶ Γ₀ (OriginalOldWirePolarisationOverlap K j) =>
        g.hom (lineAffineCoordinate K)) h
    _ = _ := congrArg y.appTop.hom (lineAffineCoordinate_pull K b)

#print axioms originalOldWirePolarisationChartCoordinate
#print axioms originalOldWirePolarisationChartCoordinate_toOverlap
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
