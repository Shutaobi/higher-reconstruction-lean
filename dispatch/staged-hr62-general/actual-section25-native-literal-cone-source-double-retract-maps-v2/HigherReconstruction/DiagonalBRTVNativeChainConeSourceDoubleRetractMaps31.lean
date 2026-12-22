import HigherReconstruction.DiagonalBRTVNativeChainConeSourceDoubleRows31

/-! The literal inclusion and projection between Cone(w) and B[1],
with w the actual second projection of Cone(f). The composite on B[1]
is the exact original identity of chain maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

def actualNativeChainConeSourceDoubleProjectRow31 {A B : BoundedCoh R}
    (f : A ⟶ B) (i : ℤ) :
    ActualNativeChainConeSourceDoubleTerm31 A B i →ₗ[R] B.cochain.X (i+1) :=
  (LinearMap.fst R _ _).comp (LinearMap.snd R _ _) +
    ((show Chain A.cochain B.cochain from f).app (i+1)).comp (LinearMap.fst R _ _)

def actualNativeChainConeSourceDoubleProject31 {A B : BoundedCoh R}
    (f : A ⟶ B) : actualNativeChainConeSourceDouble31 f ⟶ nativeShift31 B 1 :=
  (show Chain (actualNativeChainConeSourceDouble31 f).cochain (nativeShift31 B 1).cochain from {
    app i := actualNativeChainConeSourceDoubleProjectRow31 f i
    comm i := by
      rintro ⟨a,⟨b,c⟩⟩
      let F : Chain A.cochain B.cochain := f
      change (nativeShift31 B 1).cochain.d i (b + F.app (i+1) a) =
        actualNativeChainConeSourceDoubleProjectRow31 f (i+1)
          ((actualNativeChainConeSourceDouble31 f).cochain.d i (a,(b,c)))
      rw [actualNativeShiftOneSigned_d31, actualNativeChainConeSourceDouble_d31]
      change -B.cochain.d (i+1) (b + F.app (i+1) a) =
        -(B.cochain.d (i+1) b + F.app (i+1+1) c) +
          F.app (i+1+1) (-A.cochain.d (i+1) a + c)
      rw [map_add (B.cochain.d (i+1)), F.comm (i+1) a,
        map_add (F.app (i+1+1)), map_neg (F.app (i+1+1))]
      abel })

def actualNativeChainConeSourceDoubleSection31 {A B : BoundedCoh R}
    (f : A ⟶ B) : nativeShift31 B 1 ⟶ actualNativeChainConeSourceDouble31 f :=
  (show Chain (nativeShift31 B 1).cochain (actualNativeChainConeSourceDouble31 f).cochain from {
    app i := (0 : B.cochain.X (i+1) →ₗ[R] A.cochain.X (i+1)).prod
      (LinearMap.id.prod (0 : B.cochain.X (i+1) →ₗ[R] A.cochain.X (i+1+1)))
    comm i b := by
      change (actualNativeChainConeSourceDouble31 f).cochain.d i (0,(b,0)) =
        (0,((nativeShift31 B 1).cochain.d i b,0))
      rw [actualNativeChainConeSourceDouble_d31, actualNativeShiftOneSigned_d31]
      simp only [map_zero, neg_zero, add_zero] })

private theorem actualNativeChainConeSourceChain_ext31 {P Q : Cochain.{u,u} R}
    {g h : Chain P Q} (e : ∀ i x, g.app i x = h.app i x) : g = h := by
  have he : g.app = h.app := funext (fun i => LinearMap.ext (e i))
  cases g
  cases h
  cases he
  rfl

theorem actualNativeChainConeSourceDoubleSection_project31 {A B : BoundedCoh R}
    (f : A ⟶ B) : actualNativeChainConeSourceDoubleSection31 f ≫
      actualNativeChainConeSourceDoubleProject31 f = 𝟙 (nativeShift31 B 1) := by
  change Chain.comp
      (show Chain (actualNativeChainConeSourceDouble31 f).cochain (nativeShift31 B 1).cochain from
        actualNativeChainConeSourceDoubleProject31 f)
      (show Chain (nativeShift31 B 1).cochain (actualNativeChainConeSourceDouble31 f).cochain from
        actualNativeChainConeSourceDoubleSection31 f) = Chain.id (nativeShift31 B 1).cochain
  apply actualNativeChainConeSourceChain_ext31
  intro i b
  let b₀ : B.cochain.X (i+1) := b
  change b₀ + (show Chain A.cochain B.cochain from f).app (i+1) 0 = b₀
  rw [map_zero, add_zero]

#print axioms actualNativeChainConeSourceDoubleProject31
#print axioms actualNativeChainConeSourceDoubleSection31
#print axioms actualNativeChainConeSourceDoubleSection_project31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
