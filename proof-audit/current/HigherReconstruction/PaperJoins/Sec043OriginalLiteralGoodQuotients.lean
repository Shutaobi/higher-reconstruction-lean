import HigherReconstruction.PaperJoins.Sec043OriginalFixedRelative
import HigherReconstruction.HHCOSTaggedLifting

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.HHBarMap.DGSide

universe u
variable {k : Type u} [Field k]

/-- Compare the window obtained after the nonpositive-subalgebra construction
with the actual quotient of this already-nonpositive original dg algebra. -/
def windowToOriginalGood43 (X : Negative k) (c : ℤ) : Edge (X.D.window c) (X.good c) where
  f := X.D.neg.factor (Y := X.good c) c (X.D.incl.thenMap (X.projection c))
    (fun _ hi => X.trunc_below c hi)
  qi := by
    apply (X.D.neg.factor_quasi (Y := X.good c) c _ _).mpr
    intro i hi
    have e : ⇑((X.D.incl.thenMap (X.projection c)).onH i) =
        ⇑((X.projection c).onH i) ∘ ⇑(X.D.incl.onH i) :=
      funext (X.D.incl.thenMap_H (X.projection c) i)
    exact (congrArg Function.Bijective e).mpr
      ((X.cohomology_bijective c i hi).comp
        ((X.D.incl_quasi_iff.mpr (X.D.connective_of_nonpositive X.nonpos)) i))

theorem windowToOriginalGood43_read (X : Negative k) {c i : ℤ}
    (l : c ≤ i) (h : i ≤ 0) (x : H X.D i) :
    (windowToOriginalGood43 X c).equiv i (X.D.windowEquiv l h x) =
      (X.projection c).onH i x := by
  rw [AlgebraDG.windowEquiv_eq]
  refine (X.D.neg.factor_H (Y := X.good c) c (X.D.incl.thenMap (X.projection c))
    (fun _ hi => X.trunc_below c hi) i _).trans ?_
  rw [StrictDG.thenMap_H]
  exact congrArg ((X.projection c).onH i) ((X.D.inclEquiv i h).apply_symm_apply x)

/-- Input is a path on the two *literal* good quotients. Its marking is
tested on their actual projection maps. The output agrees with this given
path in every retained degree, not just on H⁰; no equality of roofs is claimed. -/
theorem liftLiteralOriginalQuotients43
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
    (matrix : Matches φ (originalDGSide X) (originalDGSide Y) d) :
    ∃ q : Zigzag X.D Y.D, (∀ x, baseLabel Y (q.equiv 0 x) = φ (baseLabel X x)) ∧
      ∀ (i : ℤ), 2-d ≤ i → i ≤ 0 → ∀ x : H X.D i,
        f.equiv i ((X.projection (2-d)).onH i x) = (Y.projection (2-d)).onH i (q.equiv i x) := by
  let c : ℤ := 2-d
  have hc : c ≤ 0 := by dsimp [c]; omega
  let ex := windowToOriginalGood43 X c
  let ey := windowToOriginalGood43 Y c
  let g := pull ex ey f
  have onOriginal (i : ℤ) (l : c ≤ i) (u : i ≤ 0) (x : H X.D i) :
      ey.equiv i (g.equiv i (X.D.windowEquiv l u x)) = f.equiv i ((X.projection c).onH i x) :=
    (pull_eval ex ey f i _).trans (congrArg (f.equiv i) (windowToOriginalGood43_read X l u x))
  have read : ∀ z, Tagged.windowLabel (X := Y.D) (baseLabel Y) hc (g.equiv 0 z) =
      φ (Tagged.windowLabel (X := X.D) (baseLabel X) hc z) := by
    intro z
    obtain ⟨x,rfl⟩ := (X.D.windowEquiv hc le_rfl).surjective z
    rw [Tagged.windowLabel_project]
    let y := (Y.D.windowEquiv hc le_rfl).symm (g.equiv 0 (X.D.windowEquiv hc le_rfl x))
    change baseLabel Y y = φ (baseLabel X x)
    apply hf x y
    have sy : Y.D.windowEquiv hc le_rfl y = g.equiv 0 (X.D.windowEquiv hc le_rfl x) :=
      (Y.D.windowEquiv hc le_rfl).apply_symm_apply _
    exact (onOriginal 0 hc le_rfl x).symm.trans
      ((congrArg (ey.equiv 0) sy.symm).trans (windowToOriginalGood43_read Y hc le_rfl y))
  obtain ⟨q, hq, follows⟩ :=
    Tagged.lift_cut (R := X.Trunc 0) (S := Y.Trunc 0) (X := X.D) (Y := Y.D)
      (P := originalDGSide X) (P' := originalDGSide Y)
      (canonicalTagged X) (canonicalTagged Y) φ d hd a b roots Z res cos g read matrix
  refine ⟨q, hq, ?_⟩
  intro i l u x
  exact (onOriginal i l u x).symm.trans
    ((congrArg (ey.equiv i) (follows i l u x)).trans (windowToOriginalGood43_read Y l u _))

#print axioms windowToOriginalGood43
#print axioms windowToOriginalGood43_read
#print axioms liftLiteralOriginalQuotients43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
