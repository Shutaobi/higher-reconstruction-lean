import HigherReconstruction.DiagonalBRTVActualKoszulFiberColumns31
import HigherReconstruction.DiagonalBRTVNativeIntegralShiftChain31
import HigherReconstruction.DiagonalAcyclic

/-! The untouched second column of the genuine K homotopy fibre is
a strict K-morphism. A quasi-isomorphism has acyclic genuine fibre,
using the exact original cone criterion and the actual signed shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
open DiagonalEnriched (Acyclic acyclic_iff_cone)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (s : A ⟶ B)

def nativeKoszulFiberProjection31 : nativeKoszulFiber31 s ⟶ A :=
  ⟨{app := nativeKoszulFiberSnd31 s
    comm := by
      intro i x
      change A.base.cochain.d i (nativeKoszulFiberSnd31 s i x) =
        nativeKoszulFiberSnd31 s (i+1) ((nativeKoszulFiber31 s).base.cochain.d i x)
      rw [← nativeKoszulFiberPair_eta31 s i x]
      simp only [nativeKoszulFiber_d_normal31,nativeKoszulFiberSnd_pair31]},
    by
      intro i x
      change nativeKoszulFiberSnd31 s (target i (-1)) ((nativeKoszulFiber31 s).action.h i x) =
        A.action.h i (nativeKoszulFiberSnd31 s i x)
      rw [← nativeKoszulFiberPair_eta31 s i x]
      simp only [nativeKoszulFiber_h_normal31,nativeKoszulFiberSnd_pair31]⟩

theorem nativeKoszulFiberProjection_pair31 (i : ℤ) (b : B.base.cochain.X (i+(-1)))
    (a : A.base.cochain.X i) :
    (nativeKoszulFiberProjection31 s).val.app i (nativeKoszulFiberPair31 s i b a) = a :=
  nativeKoszulFiberSnd_pair31 s i b a

private theorem nativeKoszulShiftNegAcyclic31 (D : BoundedCoh (P k I)) (hD : Acyclic D.cochain) :
    Acyclic (nativeShift31 D (-1)).cochain := by
  intro n y hy
  let e : (n+(-1))+1=(n+1)+(-1) := by omega
  let y' := castComponent D e.symm y
  have hy' : D.cochain.d ((n+(-1))+1) y' = 0 := by
    change D.cochain.d ((n+(-1))+1) (castComponent D e.symm y) = 0
    rw [castComponent_d,(nativeShiftZeroDifferential31 D (-1) (n+1) y).mp hy,map_zero]
  obtain ⟨x,hx⟩ := hD (n+(-1)) y' hy'
  refine ⟨-x,?_⟩
  change degreeSign (P k I) (-1) • castComponent D e (D.cochain.d (n+(-1)) (-x)) = y
  rw [map_neg,map_neg,show degreeSign (P k I) (-1) = -1 by simp [degreeSign],neg_one_smul,neg_neg,hx]
  exact (castComponent_trans D e.symm e y).trans rfl

theorem nativeKoszulFiber_acyclic_of_quasi31 (hs : quasi31 F s) :
    Acyclic (nativeKoszulFiber31 s).base.cochain :=
  nativeKoszulShiftNegAcyclic31 (nativeKoszulConeBase31 s) ((acyclic_iff_cone s.val).mpr hs)

#print axioms nativeKoszulFiberProjection31
#print axioms nativeKoszulFiberProjection_pair31
#print axioms nativeKoszulFiber_acyclic_of_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
