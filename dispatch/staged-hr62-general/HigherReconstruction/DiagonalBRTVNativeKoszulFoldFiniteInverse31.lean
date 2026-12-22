import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldQuasiInverse31

/-! Restrict the original cone primitive and its inverse to the two literal
finite-projective parity images. The equations are those of the same
matrix factorizations, not an auxiliary weak equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem foldParityProject_congr31 (A : KoszulBounded31 F) {p q : ℤ}
    (h : p%2=q%2) : foldParityProject31 A p = foldParityProject31 A q := by
  unfold foldParityProject31 foldParityPiece31
  rw [h]

def foldParityRestrict31 (u : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (p q : ℤ)
    (hu : ∀ z, foldParityProject31 B q (u z) = u (foldParityProject31 A p z)) :
    foldParityRange31 A p →ₗ[P k I] foldParityRange31 B q :=
  (u.domRestrict _).codRestrict _ (by
    intro x
    obtain ⟨z,hz⟩ := x.property
    exact ⟨u z,(hu z).trans (congrArg u hz)⟩)

variable {f : A ⟶ B}

def nativeFoldRangeInv31 (L : NativeFoldInverse31 f) (p : ℤ) :
    foldParityRange31 B p →ₗ[P k I] foldParityRange31 A p :=
  foldParityRestrict31 L.inv p p (by
    intro z
    have e := foldParityProject_congr31 A (p:=p+1+1) (q:=p) (by omega)
    exact (congrArg (fun t : Module.End (P k I) (foldTotalCarrier31 A) => t (L.inv z))
      e).symm.trans (L.invParity p z))

def nativeFoldRangeSourceH31 (L : NativeFoldInverse31 f) (p q : ℤ) (h : q%2=(p+1)%2) :
    foldParityRange31 A p →ₗ[P k I] foldParityRange31 A q :=
  foldParityRestrict31 L.sourceH p q (by
    intro z
    have e := foldParityProject_congr31 A (p:=q) (q:=p+1) h
    have h' := L.sourceParity (p-1) z
    rw [sub_add_cancel] at h'
    rw [e]
    exact h')

def nativeFoldRangeTargetH31 (L : NativeFoldInverse31 f) (p q : ℤ) (h : q%2=(p+1)%2) :
    foldParityRange31 B p →ₗ[P k I] foldParityRange31 B q :=
  foldParityRestrict31 L.targetH p q (by
    intro z
    rw [foldParityProject_congr31 B h]
    exact L.targetParity p z)

theorem nativeFoldRangeInv_d31 (L : NativeFoldInverse31 f) (p q : ℤ) (h : q%2=(p+1)%2) :
    (foldParityRangeD31 A p q h).comp (nativeFoldRangeInv31 L p) =
      (nativeFoldRangeInv31 L q).comp (foldParityRangeD31 B p q h) :=
  LinearMap.ext fun x => Subtype.ext (L.comm x.val)

theorem nativeFoldRangeInv_source31 (L : NativeFoldInverse31 f) (p q : ℤ)
    (h : q%2=(p+1)%2) (h' : p%2=(q+1)%2) (x : foldParityRange31 A p) :
    nativeFoldRangeInv31 L p (foldParityRangeMap31 f p x) -
      (foldParityRangeD31 A q p h' (nativeFoldRangeSourceH31 L p q h x) +
       nativeFoldRangeSourceH31 L q p h' (foldParityRangeD31 A p q h x)) = x :=
  Subtype.ext (L.sourceLaw x.val)

theorem nativeFoldRangeInv_target31 (L : NativeFoldInverse31 f) (p q : ℤ)
    (h : q%2=(p+1)%2) (h' : p%2=(q+1)%2) (x : foldParityRange31 B p) :
    foldParityRangeD31 B q p h' (nativeFoldRangeTargetH31 L p q h x) +
      foldParityRangeMap31 f p (nativeFoldRangeInv31 L p x) +
      nativeFoldRangeTargetH31 L q p h' (foldParityRangeD31 B p q h x) = x :=
  Subtype.ext (L.targetLaw x.val)

#print axioms foldParityProject_congr31
#print axioms nativeFoldRangeInv_d31
#print axioms nativeFoldRangeInv_source31
#print axioms nativeFoldRangeInv_target31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
