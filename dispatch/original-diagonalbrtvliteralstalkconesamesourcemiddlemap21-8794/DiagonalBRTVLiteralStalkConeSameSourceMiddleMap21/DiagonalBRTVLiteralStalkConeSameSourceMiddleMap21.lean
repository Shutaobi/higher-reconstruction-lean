import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31

/-! The ordinary native cone map when the *source stalk stays fixed*.
The two degrees are literal and the shifted source block is unchanged.
Used to compare the prescribed suspension embeddings without replacing them. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R] {A B B' : Coh R}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalStalkConeSameSourceMiddleMap21
    (f : A.M →ₗ[R] B.M) (f' : A.M →ₗ[R] B'.M)
    (v : B.M →ₗ[R] B'.M) (hv : ∀ a, v (f a) = f' a) :
    Chain (ordinaryStalkCone31 f).cochain (ordinaryStalkCone31 f').cochain := by
  let c : Chain (object B).cochain (object B').cochain := StalkComplex.morphism (M:=B) (N:=B') v
  let j : Chain (object A).cochain (object B).cochain := StalkComplex.morphism (M:=A) (N:=B) f
  let j' : Chain (object A).cochain (object B').cochain := StalkComplex.morphism (M:=A) (N:=B') f'
  have h (n : ℤ) (a : (object A).cochain.X n) : c.app n (j.app n a) = j'.app n a := by
    by_cases hn : n = 0
    · subst n
      exact hv a
    · exact @Subsingleton.elim ((object B').cochain.X n)
        (StalkComplex.nonzero_degree_trivial B' n hn) _ _
  refine { app n := ((c.app n).comp
                (LinearMap.fst R ((object B).cochain.X n) ((object A).cochain.X (n+1)))).prod
              (LinearMap.snd R ((object B).cochain.X n) ((object A).cochain.X (n+1)))
           comm n := ?_ }
  rintro ⟨b,a⟩
  apply Prod.ext
  · change (object B').cochain.d n (c.app n b) + j'.app (n+1) a =
      c.app (n+1) ((object B).cochain.d n b + j.app (n+1) a)
    rw [c.comm n b, map_add (c.app (n+1)), h (n+1) a]
  · rfl

theorem literalStalkConeSameSourceMiddleMap_app21
    (f : A.M →ₗ[R] B.M) (f' : A.M →ₗ[R] B'.M)
    (v : B.M →ₗ[R] B'.M) (hv : ∀ a, v (f a) = f' a)
    (n : ℤ) (b : (object B).cochain.X n) (a : (object A).cochain.X (n+1)) :
    (literalStalkConeSameSourceMiddleMap21 f f' v hv).app n (b,a) =
      ((StalkComplex.morphism (M:=B) (N:=B') v).app n b,a) := rfl

#print axioms literalStalkConeSameSourceMiddleMap21
#print axioms literalStalkConeSameSourceMiddleMap_app21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
