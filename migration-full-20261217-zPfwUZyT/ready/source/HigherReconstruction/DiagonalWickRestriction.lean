import HigherReconstruction.DiagonalWickWords

/-!
# Projecting all orders of the finite Wick correction
-/
namespace HigherReconstruction.DiagonalWick
noncomputable section
open CompletedDiagonalOperators KoszulWick
variable {R T V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]
variable {J : Type*} (U : V → Prop) (f : R →+* T) (g : V →ₛₗ[f] W)
    (a b : J → Module.Dual R V) (p q : J → Module.Dual T W)

def channels (a b : J → Module.Dual R V) (L : List J) : List (DualPair R V) :=
  L.map fun i => (a i,b i)

theorem project_mix (ha : ∀ j v, U v → p j (g v) = f (a j v))
    (hb : ∀ j v, U v → q j (g v) = f (b j v))
    (L : List J) (x y : E R V) (hx : Word U x) (hy : Word U y) :
    SemilinearExterior.map f g (mix (channels a b L) x y) =
    mix (channels p q L) (SemilinearExterior.map f g x) (SemilinearExterior.map f g y) := by
  induction L generalizing x y with
  | nil => exact map_mul _ _ _
  | cons i L ih =>
    change SemilinearExterior.map f g (mix ((a i,b i)::channels a b L) x y) =
      mix ((p i,q i)::channels p q L) _ _
    rw [mix_cons,mix_cons,map_sub,ih _ _ hx hy,
      ih _ _ (hx.stable_signed _) (hy.stable_c _),
      Word.project_c f g _ _ (hb i) hy]
    have hs : SemilinearExterior.map f g (signed (a i) x) =
        signed (p i) (SemilinearExterior.map f g x) := by
      change SemilinearExterior.map f g (c (a i) (sign x)) =
        c (p i) (sign (SemilinearExterior.map f g x))
      rw [Word.project_c f g _ _ (ha i) hx.stable_sign,Word.project_sign f g hx]
    rw [hs]

#print axioms project_mix
end
end HigherReconstruction.DiagonalWick
