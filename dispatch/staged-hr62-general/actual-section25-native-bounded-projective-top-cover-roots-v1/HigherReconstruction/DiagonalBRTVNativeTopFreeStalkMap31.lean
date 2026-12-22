import HigherReconstruction.DiagonalBRTVStalkFreeBoundResolution31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! A fixed finite-free cover of the actual top term maps from the
original stalk placed in that degree. All other components are zero;
closedness uses only the given zero terms above the top. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

abbrev actualNativeTopFreeCoh31 (R : Type u) [CommRing R] (m : ℕ) : Coh R :=
  {M := Fin m → R}

def actualNativeTopFreeStalk31 (R : Type u) [CommRing R] (m : ℕ) (t : ℤ) :
    BoundedCoh R :=
  nativeShift31 (object (actualNativeTopFreeCoh31 R m)) (-t)

theorem actualNativeTopFreeStalk_outside31 (m : ℕ) {t i : ℤ} (h : i ≠ t) :
    Subsingleton ((actualNativeTopFreeStalk31 R m t).cochain.X i) :=
  SYStalk.StalkComplex.nonzero_degree_trivial (actualNativeTopFreeCoh31 R m) (i + (-t)) (by omega)

theorem actualNativeTopFreeStalk_projective31 (m : ℕ) (t : ℤ) :
    NativeBoundedProjective31 (actualNativeTopFreeStalk31 R m t) :=
  nativeShiftProjective31 (-t) (actualStalkProjectiveTerms31 (actualNativeTopFreeCoh31 R m))

def actualNativeTopFreeStalkRead31 (R : Type u) [CommRing R] (m : ℕ) (t : ℤ) :
    (actualNativeTopFreeStalk31 R m t).cochain.X t →ₗ[R] (Fin m → R) :=
  castComponent (object (actualNativeTopFreeCoh31 R m)) (add_neg_cancel t)

private theorem nativeTopFreeStalkCast_right31 (E : BoundedCoh R) {i j : ℤ}
    (h : i = j) (x : E.cochain.X j) :
    castComponent E h (castComponent E h.symm x) = x := by
  subst j
  rfl

theorem actualNativeTopFreeStalkRead_onto31 (m : ℕ) (t : ℤ) :
    Function.Surjective (actualNativeTopFreeStalkRead31 R m t) := by
  intro x
  let E := object (actualNativeTopFreeCoh31 R m)
  let h : t + (-t) = 0 := add_neg_cancel t
  exact ⟨castComponent E h.symm x, nativeTopFreeStalkCast_right31 E h x⟩

def actualNativeTopFreeStalkMapApp31 (B : BoundedCoh R) (t : ℤ) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] B.cochain.X t) (i : ℤ) :
    (actualNativeTopFreeStalk31 R m t).cochain.X i →ₗ[R] B.cochain.X i :=
  if h : i = t then
    (castComponent B h.symm).comp ((p.comp (actualNativeTopFreeStalkRead31 R m t)).comp
      (castComponent (actualNativeTopFreeStalk31 R m t) h))
  else 0

def actualNativeTopFreeStalkMap31 (B : BoundedCoh R) (t : ℤ) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] B.cochain.X t)
    (hgt : ∀ i : ℤ, t < i → Subsingleton (B.cochain.X i)) :
    actualNativeTopFreeStalk31 R m t ⟶ B :=
  (show Chain (actualNativeTopFreeStalk31 R m t).cochain B.cochain from {
    app := actualNativeTopFreeStalkMapApp31 B t p
    comm i x := by
      by_cases he : i = t
      · subst i
        letI : Subsingleton (B.cochain.X (t+1)) := hgt _ (by omega)
        exact Subsingleton.elim _ _
      · letI : Subsingleton ((actualNativeTopFreeStalk31 R m t).cochain.X i) :=
          actualNativeTopFreeStalk_outside31 m he
        have hx : x = 0 := Subsingleton.elim _ _
        rw [hx, map_zero, map_zero, map_zero, map_zero] })

theorem actualNativeTopFreeStalkMap_top31 (B : BoundedCoh R) (t : ℤ) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] B.cochain.X t)
    (hgt : ∀ i : ℤ, t < i → Subsingleton (B.cochain.X i))
    (x : (actualNativeTopFreeStalk31 R m t).cochain.X t) :
    (show Chain (actualNativeTopFreeStalk31 R m t).cochain B.cochain from
      actualNativeTopFreeStalkMap31 B t p hgt).app t x =
      p (actualNativeTopFreeStalkRead31 R m t x) := by
  change actualNativeTopFreeStalkMapApp31 B t p t x = _
  rw [actualNativeTopFreeStalkMapApp31, dif_pos rfl]
  rfl

#print axioms actualNativeTopFreeStalk31
#print axioms actualNativeTopFreeStalk_projective31
#print axioms actualNativeTopFreeStalkRead_onto31
#print axioms actualNativeTopFreeStalkMap31
#print axioms actualNativeTopFreeStalkMap_top31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
