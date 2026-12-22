import HigherReconstruction.PeifferActualNodeBoothBoundedCutHomogeneous31
import HigherReconstruction.DiagonalBRTVBoundedHom

/-! Composition of the actual native right-linear graded families is
preserved by the same original e-cut, using the same signed integer
displacements as BoundedCoh.compose. This is a pre-quotient calculation. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open Characteristic.K.HExt.Polar.BRTV
universe u

def nativeRightHomCast31 {Λ : Type u} [Ring Λ] (F : NativeRightCochain31 Λ)
    {i j : ℤ} (h : i = j) : F.X i →ₗ[Λᵐᵒᵖ] F.X j := by
  subst j
  exact LinearMap.id

theorem nativeRightHomCompIndex31 (i p q : ℤ) :
    BoundedCoh.target (BoundedCoh.target i p) q = BoundedCoh.target i (p+q) := by
  simp only [BoundedCoh.target_eq, Int.add_assoc]

def nativeRightHomogeneousComp31 {Λ : Type u} [Ring Λ]
    {D E F : NativeRightCochain31 Λ} {p q : ℤ}
    (g : NativeRightHomogeneous31 E F q) (f : NativeRightHomogeneous31 D E p) :
    NativeRightHomogeneous31 D F (p+q) :=
  fun i => (nativeRightHomCast31 F (nativeRightHomCompIndex31 i p q)).comp
    ((g (BoundedCoh.target i p)).comp (f i))

#print axioms nativeRightHomCast31
#print axioms nativeRightHomogeneousComp31
end HigherReconstruction.FiniteQuotient.Corner

namespace HigherReconstruction.ResidueDual.Node
open Characteristic.K.HExt.Polar.BRTV FiniteQuotient.Corner
universe u

variable (k : Type u) [Field k] [NeZero (2:k)]

theorem actualNodeBoothBoundedCut_castHom_val31
    {F : ActualNodeBoothNativeRightCochain31 k} {loF hiF i j : ℤ}
    (ff : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (F.X n))
    (sf : ∀ n : ℤ, n < loF ∨ hiF < n → Subsingleton (F.X n)) (h : i = j)
    (x : (actualNodeBoothNativeRightBoundedCut31 k F loF hiF ff sf).cochain.X i) :
    ((BoundedCoh.castComponent (actualNodeBoothNativeRightBoundedCut31 k F loF hiF ff sf) h) x).val =
      nativeRightHomCast31 F h x.val := by
  subst j
  rfl

theorem actualNodeBoothBoundedCutHomogeneous_comp31
    {D E F : ActualNodeBoothNativeRightCochain31 k}
    {loD hiD loE hiE loF hiF : ℤ}
    (fd : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (D.X n))
    (sd : ∀ n : ℤ, n < loD ∨ hiD < n → Subsingleton (D.X n))
    (fe : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (E.X n))
    (se : ∀ n : ℤ, n < loE ∨ hiE < n → Subsingleton (E.X n))
    (ff : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (F.X n))
    (sf : ∀ n : ℤ, n < loF ∨ hiF < n → Subsingleton (F.X n))
    {p q : ℤ} (g : NativeRightHomogeneous31 E F q) (f : NativeRightHomogeneous31 D E p) :
    actualNodeBoothBoundedCutHomogeneous31 k fd sd ff sf (p+q) (nativeRightHomogeneousComp31 g f) =
      BoundedCoh.compose (actualNodeBoothBoundedCutHomogeneous31 k fe se ff sf q g)
        (actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se p f) := by
  let A := actualNodeBoothNativeRightBoundedCut31 k D loD hiD fd sd
  let B := actualNodeBoothNativeRightBoundedCut31 k E loE hiE fe se
  let Z := actualNodeBoothNativeRightBoundedCut31 k F loF hiF ff sf
  let fcut : BoundedCoh.Homogeneous A B p :=
    actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se p f
  let gcut : BoundedCoh.Homogeneous B Z q :=
    actualNodeBoothBoundedCutHomogeneous31 k fe se ff sf q g
  funext i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let h := nativeRightHomCompIndex31 i p q
  let y : Z.cochain.X (BoundedCoh.target (BoundedCoh.target i p) q) :=
    gcut (BoundedCoh.target i p) (fcut i x)
  have hf : (fcut i x).val = f i x.val :=
    actualNodeBoothBoundedCutHomogeneous_val31 k fd sd fe se p f i x
  have hg : y.val = g (BoundedCoh.target i p) (fcut i x).val :=
    actualNodeBoothBoundedCutHomogeneous_val31 k fe se ff sf q g
      (BoundedCoh.target i p) (fcut i x)
  have hy : y.val = g (BoundedCoh.target i p) (f i x.val) :=
    hg.trans (congrArg (g (BoundedCoh.target i p)) hf)
  change (actualNodeBoothBoundedCutHomogeneous31 k fd sd ff sf (p+q)
    (nativeRightHomogeneousComp31 g f) i x).val = ((BoundedCoh.castComponent Z h) y).val
  calc
    _ = nativeRightHomogeneousComp31 g f i x.val :=
      actualNodeBoothBoundedCutHomogeneous_val31 k fd sd ff sf (p+q)
        (nativeRightHomogeneousComp31 g f) i x
    _ = nativeRightHomCast31 F h (g (BoundedCoh.target i p) (f i x.val)) := rfl
    _ = nativeRightHomCast31 F h y.val := congrArg (nativeRightHomCast31 F h) hy.symm
    _ = _ := (actualNodeBoothBoundedCut_castHom_val31 k ff sf h y).symm

#print axioms actualNodeBoothBoundedCut_castHom_val31
#print axioms actualNodeBoothBoundedCutHomogeneous_comp31
end HigherReconstruction.ResidueDual.Node
end
