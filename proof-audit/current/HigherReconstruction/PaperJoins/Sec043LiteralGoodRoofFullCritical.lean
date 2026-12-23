import HigherReconstruction.PaperJoins.Sec043OriginalLiteralGoodQuotients
import HigherReconstruction.PaperJoins.Sec043OriginalZeroPairZigzag

/-! Same literal good-cutoff roof and its fixed H⁰-algebra map. The
hypothesis is a bijection linear over the whole enveloping algebra, not
over k and not on the two-sided radical quotient. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.HHBarMap.DGSide
universe u
variable {k : Type u} [Field k]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
theorem liftLiteralGoodFromFullCriticalBimodule43
    (X Y : Negative k) [Nontrivial X.D.T] [Nontrivial Y.D.T]
    (φ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0) (d : ℤ) (hd : 2 ≤ d)
    (a : StageData (originalDGSide X) d) (b : StageData (originalDGSide Y) d)
    (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [IsNoetherianRing Z] [Module.Finite Z (X.Trunc 0)]
    [IsLocalRing Z] [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (cos : HasEnvelope a.M a.m)
    (f : Zigzag (X.good (2-d)) (Y.good (2-d)))
    (hf : ∀ (x : H X.D 0) (y : H Y.D 0),
      f.equiv 0 ((X.projection (2-d)).onH 0 x) = (Y.projection (2-d)).onH 0 y →
        baseLabel Y y = φ (baseLabel X x))
    (full : Rebase.layers φ (quotientPresents X (HomBasis.choose X.D))
      (quotientPresents Y (HomBasis.choose Y.D)) (1-d)) :
    ∃ q : Zigzag X.D Y.D, (∀ x, baseLabel Y (q.equiv 0 x) = φ (baseLabel X x)) ∧
      ∀ (i : ℤ), 2-d ≤ i → i ≤ 0 → ∀ x : H X.D i,
        f.equiv i ((X.projection (2-d)).onH i x) =
          (Y.projection (2-d)).onH i (q.equiv i x) := by
  let c := 2-d
  have hc : c ≤ 0 := dgCutoff d hd
  let ex := windowToOriginalGood43 X c
  let ey := windowToOriginalGood43 Y c
  let g := pull ex ey f
  have read : ∀ z, Tagged.windowLabel (X := Y.D) (baseLabel Y) hc (g.equiv 0 z) =
      φ (Tagged.windowLabel (X := X.D) (baseLabel X) hc z) := by
    intro z
    obtain ⟨x,rfl⟩ := (X.D.windowEquiv hc le_rfl).surjective z
    rw [Tagged.windowLabel_project]
    let y := (Y.D.windowEquiv hc le_rfl).symm (g.equiv 0 (X.D.windowEquiv hc le_rfl x))
    change baseLabel Y y = φ (baseLabel X x)
    apply hf x y
    have byPull : ey.equiv 0 (g.equiv 0 (X.D.windowEquiv hc le_rfl x)) =
        f.equiv 0 ((X.projection c).onH 0 x) :=
      (pull_eval ex ey f 0 _).trans (congrArg (f.equiv 0) (windowToOriginalGood43_read X hc le_rfl x))
    have sy : Y.D.windowEquiv hc le_rfl y = g.equiv 0 (X.D.windowEquiv hc le_rfl x) :=
      (Y.D.windowEquiv hc le_rfl).apply_symm_apply _
    exact byPull.symm.trans
      ((congrArg (ey.equiv 0) sy.symm).trans (windowToOriginalGood43_read Y hc le_rfl y))
  let p := Tagged.toCutAt (R := X.Trunc 0) (S := Y.Trunc 0) (X := X.D) (Y := Y.D)
    (P := originalDGSide X) (P' := originalDGSide Y) (canonicalTagged X) (canonicalTagged Y) g
  have cutRead : Reads φ (dgCutoff d hd) p :=
    Tagged.toCutAt_reads (R := X.Trunc 0) (S := Y.Trunc 0) (X := X.D) (Y := Y.D)
      (P := originalDGSide X) (P' := originalDGSide Y)
      (canonicalTagged X) (canonicalTagged Y) φ hc g read
  have got := path_determination (P₁ := originalDGSide X) (P₂ := originalDGSide Y)
    (M := a.M) (N := b.M) φ a.t b.t a.qi b.qi a.m b.m d hd a.coords b.coords
    a.fg b.fg a.above b.above roots Z res p cutRead cos
  have matrix : Matches φ (originalDGSide X) (originalDGSide Y) d := got.2.2.2.1.mpr full
  exact liftLiteralOriginalQuotients43 X Y φ d hd a b roots Z res cos f hf matrix

/-- In the acyclic case the actual earlier zigzag works for the *supplied*
cutoff path in *every* retained degree. We do not identify the roofs. -/
theorem originalZeroZigzagFollowsLiteralGood43 (X Y : Negative k)
    (φ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0) (hx : Subsingleton (H X.D 0))
    (c : ℤ) (f : Zigzag (X.good c) (Y.good c)) :
    ∃ q : Zigzag X.D Y.D, (∀ x, baseLabel Y (q.equiv 0 x) = φ (baseLabel X x)) ∧
      ∀ (i : ℤ), c ≤ i → i ≤ 0 → ∀ x : H X.D i,
        f.equiv i ((X.projection c).onH i x) = (Y.projection c).onH i (q.equiv i x) := by
  refine ⟨originalZeroZigzag X Y φ hx, originalZeroZigzag_mark X Y φ hx, ?_⟩
  intro i l _ x
  have ht := originalZeroAllDegrees Y (originalZeroAcross X Y φ hx) i
  have onto := (Y.cohomology_bijective c i l).surjective
  have small : Subsingleton (H (Y.good c) i) := by
    constructor
    intro v w
    obtain ⟨v',rfl⟩ := onto v
    obtain ⟨w',rfl⟩ := onto w
    exact congrArg ((Y.projection c).onH i) (ht.elim v' w')
  exact small.elim _ _

#print axioms liftLiteralGoodFromFullCriticalBimodule43
#print axioms originalZeroZigzagFollowsLiteralGood43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
