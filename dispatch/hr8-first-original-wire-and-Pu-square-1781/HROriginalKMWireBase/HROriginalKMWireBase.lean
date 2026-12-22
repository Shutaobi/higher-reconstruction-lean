import D5GeoKMUniversalFirstActualVCutForward
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Both literal first wire-chart projections are over the original hypersurface

The variable distinguishing the first two frames, V or U, is not a variable
of this target. The target keeps Xhat, Yhat, Zhat and the five original roots.
Both equations AC+BD use the actual coefficients of the first graph and
vanish in its two exact wire quotients. Equality on the common open can
therefore be checked on just these original coordinates.
-/

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase

universe u v

noncomputable section

variable (K : Type u) [Field K]

abbrev Coeff := MvPolynomial (Option (Fin 5)) K
abbrev Raw := MvPolynomial Bool (Coeff K)

def z : Coeff K := MvPolynomial.X none
def root (j : Fin 5) : Coeff K := MvPolynomial.X (some j)
def sigma (n : ℕ) : Coeff K :=
  ∑ J ∈ (Finset.univ : Finset (Fin 5)).powersetCard n, ∏ j ∈ J, root K j

def p : Coeff K := z K ^ 2 - sigma K 2 * z K + sigma K 4
def s : Coeff K := sigma K 1 * z K - sigma K 3
def x : Raw K := MvPolynomial.X false
def y : Raw K := MvPolynomial.X true

def equation : Raw K :=
  (x K - MvPolynomial.C (p K)) * (x K + MvPolynomial.C (p K)) +
  (y K - MvPolynomial.C (s K)) *
    (MvPolynomial.C (z K) * (y K + MvPolynomial.C (s K)) +
      MvPolynomial.C (2 * sigma K 5))

abbrev EquationIdeal := Ideal.span ({equation K} : Set (Raw K))
abbrev Surface := Raw K ⧸ EquationIdeal K

private def coeffVariable : Option (Fin 5) → OldUParam
  | none => .z
  | some j => .root j

def coeffInAmbient : Coeff K →+* OldUBase K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X (coeffVariable j))

private theorem coeff_constant (k : K) :
    coeffInAmbient K (MvPolynomial.C k) = MvPolynomial.C k :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem coeff_z : coeffInAmbient K (z K) = oldUZ K :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem coeff_root (j : Fin 5) : coeffInAmbient K (root K j) = oldURoot K j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem coeff_sigma (n : ℕ) : coeffInAmbient K (sigma K n) = oldUSigma K n := by
  simp only [sigma, oldUSigma, map_sum, map_prod, coeff_root]

private theorem coeff_p : coeffInAmbient K (p K) = oldUP K := by
  simp only [p, oldUP, map_pow, map_sub, map_mul, map_add, coeff_z, coeff_sigma]

private theorem coeff_s : coeffInAmbient K (s K) = oldUS K := by
  simp only [s, oldUS, map_sub, map_mul, coeff_z, coeff_sigma]

def rawInAmbient : Raw K →+* FirstUProduct K := MvPolynomial.map (coeffInAmbient K)

theorem original_equation_read : rawInAmbient K (equation K) = firstUProdF K := by
  simp only [rawInAmbient, equation, x, y, firstUProdF, firstUProdA, firstUProdB,
    firstUProdC, firstUProdD, firstUProdX, firstUProdY, map_add, map_sub, map_mul,
    MvPolynomial.map_X, MvPolynomial.map_C, coeff_p, coeff_s, coeff_z, coeff_sigma, map_ofNat]

variable {A : Type v} [CommRing A]

def readSurface (f : FirstUProduct K →+* A) (hf : f (firstUProdF K) = 0) : Surface K →+* A :=
  Ideal.Quotient.lift (EquationIdeal K) (f.comp (rawInAmbient K)) (by
    have hI : EquationIdeal K ≤ RingHom.ker (f.comp (rawInAmbient K)) := by
      apply Ideal.span_le.mpr
      intro a ha
      have he : a = equation K := Set.mem_singleton_iff.mp ha
      rw [he]
      exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, original_equation_read, hf])
    exact fun _ ha => RingHom.mem_ker.mp (hI ha))

def uRead : Surface K →+* FirstUProductCut K :=
  readSurface K (firstUProductCutRead K) (Ideal.Quotient.eq_zero_iff_mem.mpr (firstUProdF_mem_wire K))

def vRead : Surface K →+* FirstVProductCut K :=
  readSurface K (firstVProductCutRead K) (Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K))

def uProjection : Spec (.of (FirstUProductCut K)) ⟶ Spec (.of (Surface K)) :=
  Spec.map (CommRingCat.ofHom (uRead K))

def vProjection : Spec (.of (FirstVProductCut K)) ⟶ Spec (.of (Surface K)) :=
  Spec.map (CommRingCat.ofHom (vRead K))

/-- Agreement of arbitrary local readings on the original five roots and
three coordinates (and K) implies agreement of the full hypersurface map.
No agreement of the reciprocal chart coordinate V/U is required. -/
theorem readSurface_eq_of_original_coordinates
    (f g : FirstUProduct K →+* A) (hf : f (firstUProdF K) = 0) (hg : g (firstUProdF K) = 0)
    (hK : ∀ a : K, f (MvPolynomial.C (MvPolynomial.C a)) = g (MvPolynomial.C (MvPolynomial.C a)))
    (hX : f (firstUProdX K) = g (firstUProdX K))
    (hY : f (firstUProdY K) = g (firstUProdY K))
    (hZ : f (MvPolynomial.C (oldUZ K)) = g (MvPolynomial.C (oldUZ K)))
    (hroot : ∀ j : Fin 5,
      f (MvPolynomial.C (oldURoot K j)) = g (MvPolynomial.C (oldURoot K j))) :
    readSurface K f hf = readSurface K g hg := by
  have hC : f.comp (MvPolynomial.C.comp (coeffInAmbient K)) =
      g.comp (MvPolynomial.C.comp (coeffInAmbient K)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (MvPolynomial.C (coeffInAmbient K (MvPolynomial.C a))) =
        g (MvPolynomial.C (coeffInAmbient K (MvPolynomial.C a)))
      rw [coeff_constant]
      exact hK a
    · intro j
      cases j with
      | none =>
        change f (MvPolynomial.C (coeffInAmbient K (z K))) =
          g (MvPolynomial.C (coeffInAmbient K (z K)))
        rw [coeff_z]
        exact hZ
      | some j =>
        change f (MvPolynomial.C (coeffInAmbient K (root K j))) =
          g (MvPolynomial.C (coeffInAmbient K (root K j)))
        rw [coeff_root]
        exact hroot j
  apply Ideal.Quotient.ringHom_ext
  change f.comp (rawInAmbient K) = g.comp (rawInAmbient K)
  apply MvPolynomial.ringHom_ext
  · intro c
    change f (rawInAmbient K (MvPolynomial.C c)) = g (rawInAmbient K (MvPolynomial.C c))
    simp only [rawInAmbient, MvPolynomial.map_C]
    exact DFunLike.congr_fun hC c
  · intro j
    change f (rawInAmbient K (MvPolynomial.X j)) = g (rawInAmbient K (MvPolynomial.X j))
    simp only [rawInAmbient, MvPolynomial.map_X]
    cases j
    · exact hX
    · exact hY

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase

#print axioms original_equation_read
#print axioms uProjection
#print axioms vProjection
#print axioms readSurface_eq_of_original_coordinates
