import HigherReconstruction.DiagonalConeTriangle

/-! Exactness of the existing mapping cone of an actual quasi map,
and its scalar regularity written on the literal two components. -/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower
universe u v

variable {R : Type u} [CommRing R] {D E : Cochain.{u,v} R} (f : Chain D E)

theorem mappingCone_everyCycleBoundary31 (hf : Quasi f) (n : ℤ)
    (z : (mappingCone f).X (n + 1)) (hz : (mappingCone f).d (n + 1) z = 0) :
    ∃ a : (mappingCone f).X n, (mappingCone f).d n a = z := by
  have htop : E.d (n + 1) z.1 + f.app (n + 1 + 1) z.2 = 0 := congrArg Prod.fst hz
  have hbot : -D.d (n + 1 + 1) z.2 = 0 := congrArg Prod.snd hz
  have hx : D.d (n + 1 + 1) z.2 = 0 := neg_eq_zero.mp hbot
  have hfx : E.d (n + 1) (-z.1) = f.app (n + 1 + 1) z.2 := by
    rw [map_neg]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_iff_add_eq_zero.mpr htop)
  obtain ⟨u, hu⟩ := hf.detect (n + 1) z.2 hx ⟨-z.1, hfx⟩
  have hy : E.d (n + 1) (z.1 + f.app (n + 1) u) = 0 := by
    rw [map_add, f.comm, hu]
    exact htop
  obtain ⟨v, hv, w, hw⟩ := hf.lift n _ hy
  refine ⟨(w, v - u), Prod.ext ?_ ?_⟩
  · change E.d n w + f.app (n + 1) (v - u) = z.1
    calc
      _ = (f.app (n + 1) v + E.d n w) - f.app (n + 1) u := by
        rw [map_sub]
        abel
      _ = z.1 := by rw [hw, add_sub_cancel_right]
  · change -D.d (n + 1) (v - u) = z.2
    rw [map_sub, hv, hu, zero_sub, neg_neg]

theorem mappingCone_scalar_regular31 (r : R)
    (hD : ∀ n : ℤ, Function.Injective (fun x : D.X n => r • x))
    (hE : ∀ n : ℤ, Function.Injective (fun x : E.X n => r • x)) (n : ℤ) :
    Function.Injective (fun x : (mappingCone f).X n => r • x) := by
  intro x y h
  exact Prod.ext (hE n (congrArg Prod.fst h)) (hD (n + 1) (congrArg Prod.snd h))

#print axioms mappingCone_everyCycleBoundary31
#print axioms mappingCone_scalar_regular31
end HigherReconstruction.DiagonalTriangle
