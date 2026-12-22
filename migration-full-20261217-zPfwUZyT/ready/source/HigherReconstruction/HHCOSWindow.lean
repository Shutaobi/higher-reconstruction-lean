import HigherReconstruction.HHCOSGoodMap

/-!
# Every oriented dg zigzag admits simultaneous good truncation

Use the full nonpositive subalgebra first, then quotient by the low
weights and the bottom boundaries. The comparison with the untruncated
cohomology is natural in every degree c ≤ i ≤ 0. In particular it is
valid across arbitrarily many backward arrows.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}


variable (c : ℤ)

def AlgebraDG.neg (X : AlgebraDG k) : Negative k := ⟨X.tau,X.tau_nonpositive⟩

def AlgebraDG.window (X : AlgebraDG k) (c : ℤ) : AlgebraDG k := X.neg.good c

def AlgebraDG.windowEquiv (X : AlgebraDG k) {c i : ℤ} (l : c ≤ i) (h : i ≤ 0) :
    H X i ≃ₗ[k] H (X.window c) i :=
  (X.inclEquiv i h).symm.trans (X.neg.cohomologyCut c i l)

theorem AlgebraDG.windowEquiv_eq (X : AlgebraDG k) {c i : ℤ} (l : c ≤ i) (h : i ≤ 0)
    (x : H X i) : X.windowEquiv l h x =
    (X.neg.projection c).onH i ((X.inclEquiv i h).symm x) := rfl

theorem AlgebraDG.window_below (X : AlgebraDG k) (i : ℤ) (l : i < c) :
    (X.window c).W i = ⊥ := X.neg.trunc_below c l

theorem AlgebraDG.window_above (X : AlgebraDG k) (i : ℤ) (l : 0 < i) :
    (X.window c).W i = ⊥ := X.neg.trunc_above c l

namespace Edge
variable (f : Edge X Y)

def window : Edge (X.window c) (Y.window c) where
  f := X.neg.factor (Y:=Y.window c) c (f.tau.f.thenMap (Y.neg.projection c)) (Y.window_below c)
  qi := by
    apply (X.neg.factor_quasi (Y:=Y.window c) c _ _).mpr
    intro i hi
    have e : ⇑((f.tau.f.thenMap (Y.neg.projection c)).onH i) =
        ⇑((Y.neg.projection c).onH i) ∘ ⇑(f.tau.f.onH i) :=
      funext (f.tau.f.thenMap_H (Y.neg.projection c) i)
    exact (congrArg Function.Bijective e).mpr
      ((Y.neg.cohomology_bijective c i hi).comp (f.tau.qi i))

theorem window_commute (i : ℤ) (x : H X.tau i) :
    (f.window c).equiv i ((X.neg.projection c).onH i x) =
      (Y.neg.projection c).onH i (f.tau.equiv i x) :=
  (X.neg.factor_H (Y:=Y.window c) c (f.tau.f.thenMap (Y.neg.projection c))
    (Y.window_below c) i x).trans (f.tau.f.thenMap_H _ _ _)

variable {c}
theorem window_natural {i : ℤ} (l : c ≤ i) (h : i ≤ 0) (x : H X i) :
    (f.window c).equiv i (X.windowEquiv l h x) =
      Y.windowEquiv l h (f.equiv i x) := by
  rw [AlgebraDG.windowEquiv_eq,AlgebraDG.windowEquiv_eq,window_commute,tau_equiv]

end Edge

def Zigzag.window (p : Zigzag X Y) : Zigzag (X.window c) (Y.window c) :=
  p.map (fun D => D.window c) (Edge.window c)

variable {c}

theorem Zigzag.window_natural (p : Zigzag X Y) {i : ℤ} (l : c ≤ i) (h : i ≤ 0) (x : H X i) :
    (p.window c).equiv i (X.windowEquiv l h x) =
      Y.windowEquiv l h (p.equiv i x) :=
  Zigzag.map_natural (fun D => D.window c) (Edge.window c) i (fun D => D.windowEquiv l h)
    (fun f t => f.window_natural l h t) p x

end HigherReconstruction.HHPrimitive.COS
