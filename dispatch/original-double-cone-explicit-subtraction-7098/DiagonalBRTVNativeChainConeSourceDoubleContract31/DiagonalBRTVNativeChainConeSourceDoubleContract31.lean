import HigherReconstruction.DiagonalBRTVNativeChainConeSourceDoubleRetractMaps31
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! The literal degree-minus-one homotopy on Cone(w), with its exact
signed residues on the original three slots. No SES or triangle axiom
is needed for this chain retraction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

open NativeHomotopy (NativeHomotopic)

def actualNativeChainConeSourceDoubleHomotopy31 {A B : BoundedCoh R}
    (f : A ⟶ B) (i : ℤ) :
    (actualNativeChainConeSourceDouble31 f).cochain.X (i+1) →ₗ[R]
      (actualNativeChainConeSourceDouble31 f).cochain.X i :=
  (0 : ActualNativeChainConeSourceDoubleTerm31 A B (i+1) →ₗ[R] A.cochain.X (i+1)).prod
    ((0 : ActualNativeChainConeSourceDoubleTerm31 A B (i+1) →ₗ[R] B.cochain.X (i+1)).prod
      (LinearMap.fst R (A.cochain.X (i+1+1)) (B.cochain.X (i+1+1) × A.cochain.X (i+1+1+1))))

theorem actualNativeChainConeSourceDouble_contract31 {A B : BoundedCoh R}
    (f : A ⟶ B) :
    NativeHomotopic (A:=actualNativeChainConeSourceDouble31 f)
      (B:=actualNativeChainConeSourceDouble31 f) (𝟙 (actualNativeChainConeSourceDouble31 f))
      (actualNativeChainConeSourceDoubleProject31 f ≫ actualNativeChainConeSourceDoubleSection31 f) := by
  refine ⟨actualNativeChainConeSourceDoubleHomotopy31 f, ?_⟩
  intro i x
  change ActualNativeChainConeSourceDoubleTerm31 A B (i+1) at x
  rcases x with ⟨a,⟨b,c⟩⟩
  let F : Chain A.cochain B.cochain := f
  change @Sub.sub (ActualNativeChainConeSourceDoubleTerm31 A B (i+1)) _
      (a,(b,c)) (0,(b + F.app (i+1+1) a,0)) =
    @Add.add (ActualNativeChainConeSourceDoubleTerm31 A B (i+1)) _
      ((actualNativeChainConeSourceDouble31 f).cochain.d i (0,(0,a)))
      (0,(0,((actualNativeChainConeSourceDouble31 f).cochain.d (i+1) (a,(b,c))).1))
  rw [actualNativeChainConeSourceDouble_d31 f i 0 0 a,
    actualNativeChainConeSourceDouble_d31 f (i+1) a b c]
  apply Prod.ext
  · change a - 0 = (-A.cochain.d (i+1) 0 + a) + 0
    simp only [map_zero, neg_zero, zero_add, add_zero, sub_zero]
  · apply Prod.ext
    · change b - (b + F.app (i+1+1) a) =
        -(B.cochain.d (i+1) 0 + F.app (i+1+1) a) + 0
      rw [map_zero]
      abel
    · change c - 0 = A.cochain.d (i+1+1) a + (-A.cochain.d (i+1+1) a + c)
      abel

#print axioms actualNativeChainConeSourceDoubleHomotopy31
#print axioms actualNativeChainConeSourceDouble_contract31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
