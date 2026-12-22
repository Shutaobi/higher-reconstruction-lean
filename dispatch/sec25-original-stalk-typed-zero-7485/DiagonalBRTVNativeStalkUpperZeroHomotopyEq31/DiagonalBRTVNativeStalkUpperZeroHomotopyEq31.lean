import HigherReconstruction.DiagonalBRTVNativeSparseChainNullRow31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! From a true native signed homotopy of maps to the actual stalk, its
only potentially nonzero component at degree 0 is already identical
when the same source has zero X^1. This gives a literal chain equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower SYStalk
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeStalkUpperZero_chainExt31 {A B : Cochain.{u,u} R}
    {f g : Chain A B} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem actualNativeStalkChain_eq_of_homotopy_and_subsingletonOne31
    {X : BoundedCoh R} (M : Coh R) (f g : X ⟶ StalkBounded.object M)
    (h : NativeHomotopic (A:=X) (B:=StalkBounded.object M) f g)
    (hX : Subsingleton (X.cochain.X 1)) : f = g := by
  let P : Chain X.cochain (StalkComplex.single M) := f
  let Q : Chain X.cochain (StalkComplex.single M) := g
  obtain ⟨H,hH⟩ := h
  have e : P.app = Q.app := by
    funext i
    apply LinearMap.ext
    intro x
    by_cases hi : i = 0
    · subst i
      have h0 := hH (Int.negSucc 0) x
      change P.app 0 x - Q.app 0 x =
        (0 : (StalkBounded.object M).cochain.X 0) + H 0 (X.cochain.d 0 x) at h0
      have z : X.cochain.d 0 x = 0 := @Subsingleton.elim _ hX _ _
      rw [z, map_zero, add_zero] at h0
      exact sub_eq_zero.mp h0
    · exact @Subsingleton.elim _ (StalkComplex.nonzero_degree_trivial M i hi) _ _
  exact actualNativeStalkUpperZero_chainExt31 e

#print axioms actualNativeStalkChain_eq_of_homotopy_and_subsingletonOne31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
