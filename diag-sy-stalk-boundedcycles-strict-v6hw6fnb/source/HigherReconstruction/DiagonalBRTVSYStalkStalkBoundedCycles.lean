import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-!
# Ordinary H⁰ of the same bounded stalks before localization

The graded Hom between two actual [0,0] stalks has no nonzero
homogeneous maps outside degree zero. Thus there are no degree-zero
boundaries, and the existing ordinary morphism identifies exactly
with the underlying degree-zero map (and hence its class).
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded

universe u
variable {R : Type u} [CommRing R] {M N : Coh R}

theorem homogeneous_off_zero (q : ℤ) (hq : q ≠ 0)
    (a : BoundedCoh.Homogeneous (object M) (object N) q) : a = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  by_cases hi : i = 0
  · subst i
    have ht : BoundedCoh.target 0 q ≠ 0 := by
      simpa only [BoundedCoh.target_eq, Int.zero_add] using hq
    letI : Subsingleton ((object N).cochain.X (BoundedCoh.target 0 q)) :=
      StalkComplex.nonzero_degree_trivial N _ ht
    exact Subsingleton.elim _ _
  · letI : Subsingleton ((object M).cochain.X i) :=
      StalkComplex.nonzero_degree_trivial M i hi
    have hx : x = (0 : (object M).cochain.X i) := Subsingleton.elim _ _
    simp only [hx, map_zero]

theorem every_degree_zero_closed
    (a : BoundedCoh.Homogeneous (object M) (object N) 0) :
    BoundedCoh.delta 0 a = 0 :=
  homogeneous_off_zero (M:=M) (N:=N) (0+1) (by decide) (BoundedCoh.delta 0 a)

theorem no_degree_zero_boundaries
    (a : BoundedCoh.Homogeneous (object M) (object N) (-1)) :
    BoundedCoh.delta (-1) a = 0 := by
  rw [homogeneous_off_zero (-1) (by decide) a]
  exact (BoundedCoh.differential (A:=object M) (B:=object N) (-1)).map_zero

theorem ordinary_recover
    (a : BoundedCoh.Homogeneous (object M) (object N) 0) :
    (ordinary (M:=M) (N:=N) (a 0)).val = a := by
  funext i
  by_cases hi : i = 0
  · subst i
    rfl
  · apply LinearMap.ext
    intro x
    have ht : BoundedCoh.target i 0 ≠ 0 := by
      simpa only [BoundedCoh.target_eq, Int.add_zero] using hi
    letI : Subsingleton ((object N).cochain.X (BoundedCoh.target i 0)) :=
      StalkComplex.nonzero_degree_trivial N _ ht
    exact Subsingleton.elim _ _

/-- The ordinary morphism space is precisely the cycles on the actual
stalks. The preceding no-boundaries theorem identifies its H⁰ reading. -/
def ordinaryCycles : (M.M →ₗ[R] N.M) ≃
    {a : BoundedCoh.Homogeneous (object M) (object N) 0 // BoundedCoh.delta 0 a = 0} where
  toFun := ordinary
  invFun := fun a => a.val 0
  left_inv := ordinary_zero
  right_inv := fun a => Subtype.ext (ordinary_recover a.val)

#print axioms homogeneous_off_zero
#print axioms every_degree_zero_closed
#print axioms no_degree_zero_boundaries
#print axioms ordinary_recover
#print axioms ordinaryCycles

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
