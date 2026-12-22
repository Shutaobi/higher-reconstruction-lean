import HigherReconstruction.PeifferCentreReduced
import HigherReconstruction.PeifferOrbitCochains

/-!
For the ordinary cyclic invariant of an h-adjoined quotient, the reduced principal
parts are compared with the actual central localization quotient. Compute this
comparison on a fraction, then evaluate the ordinary cochain pushforward on the
fraction with numerator and denominator transported by the same algebra map.
-/
noncomputable section
open scoped TensorProduct

namespace HigherReconstruction.ResidueDual.Series
open PowerSeries

universe u
variable {k Z B D : Type u} [Field k] [CommRing Z] [Algebra (O k) Z]
  [Ring B] [Algebra (O k) B] [Algebra Z B] [IsScalarTower (O k) Z B]
  [AddCommGroup D] [Module (O k) D] [Module Z D] [IsScalarTower (O k) Z D]

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 180000

variable (g : Z)
  (h : (Ideal.span {algebraMap (O k) Z X}).radical = (Ideal.span {g}).radical)
  (f : B →ₗ[Z] D) [IsLocalizedModule (Submonoid.powers g) f]

private def gDenom (g : Z) (i : ℕ) : Submonoid.powers g := ⟨g ^ i, ⟨i,rfl⟩⟩

private theorem localizationComparison_fraction {b : ℕ} {v : Z}
    (hb : (algebraMap (O k) Z (X : O k)) ^ b = g * v) (i : ℕ) (x : B) (z : D)
    (hz : g ^ i • z = f x) :
    localizationComparison g h f z =
      (frac 1 (b * i) : L k) ⊗ₜ[O k] (v ^ i • x) := by
  have hpow : algebraMap (O k) Z ((X : O k) ^ (b * i)) = v ^ i * g ^ i := by
    rw [map_pow,pow_mul,hb,mul_pow,mul_comm]
  have hscaled : (X : O k) ^ (b * i) • z = f (v ^ i • x) := by
    rw [← IsScalarTower.algebraMap_smul Z,hpow,mul_smul,hz,map_smul]
  have hf : (X : O k) ^ (b * i) • (frac 1 (b * i) : L k) = 1 := by
    rw [frac_mul_series,mul_one]
    calc
      frac ((X : O k) ^ (b * i)) (b * i) = frac 1 0 := by
        simpa only [one_mul,Nat.zero_add] using (frac_shift (k:=k) 1 0 (b * i))
      _ = 1 := by rw [frac_of_series,map_one]
  apply IsLocalizedModule.smul_injective (lattice (k:=k) (B:=B))
    (gDenom (X : O k) (b * i))
  change (X : O k) ^ (b * i) • localizationComparison g h f z =
    (X : O k) ^ (b * i) • ((frac 1 (b * i) : L k) ⊗ₜ[O k] (v ^ i • x))
  have hround : (X : O k) ^ (b * i) • localizationComparison g h f z =
      lattice (k:=k) (v ^ i • x) := by
    calc
      _ = localizationComparison g h f ((X : O k) ^ (b * i) • z) :=
        (map_smul (localizationComparison g h f) _ _).symm
      _ = localizationComparison g h f (f (v ^ i • x)) :=
        congrArg (localizationComparison g h f) hscaled
      _ = _ := localizationComparison_apply g h f (v ^ i • x)
  rw [hround]
  change (1 : L k) ⊗ₜ[O k] (v ^ i • x) =
    (((X : O k) ^ (b * i)) • (frac 1 (b * i) : L k)) ⊗ₜ[O k] (v ^ i • x)
  exact congrArg (fun a : L k => a ⊗ₜ[O k] (v ^ i • x)) hf.symm

theorem principalComparison_fraction {b : ℕ} {v : Z}
    (hb : (algebraMap (O k) Z (X : O k)) ^ b = g * v) (i : ℕ) (x : B) :
    principalComparison g h f
      ((LinearMap.range (f.restrictScalars (O k))).mkQ
        (IsLocalizedModule.mk' f x (gDenom g i))) =
      Parameter.slot (k:=k) (R:=B) (b * i) (v ^ i • x) := by
  have hz : g ^ i • IsLocalizedModule.mk' f x (gDenom g i) = f x :=
    IsLocalizedModule.mk'_cancel' f x (gDenom g i)
  change principal (k:=k)
    (localizationComparison g h f (IsLocalizedModule.mk' f x (gDenom g i))) =
      principal (k:=k) ((frac 1 (b * i) : L k) ⊗ₜ[O k] (v ^ i • x))
  exact congrArg (principal (k:=k)) (localizationComparison_fraction g h f hb i x _ hz)

variable [Algebra k B] [IsScalarTower k (O k) B]
  [Module.Finite k (B ⧸ atX k B)]

/-- The same composite used in centralReduced, now with the comparison fixed as
a named map so that its image on a specified fraction can also be stated. -/
def reducedPrincipalComparison (sep : Separated k B) :
    (D ⧸ LinearMap.range (f.restrictScalars (O k))) ≃ₗ[O k] Principal k (Red k B) :=
  (principalComparison g h f).trans (Parameter.Quotient.reduction sep)

theorem reducedPrincipalComparison_fraction (sep : Separated k B) {b : ℕ} {v : Z}
    (hb : (algebraMap (O k) Z (X : O k)) ^ b = g * v) (i : ℕ) (x : B) :
    reducedPrincipalComparison g h f sep
      ((LinearMap.range (f.restrictScalars (O k))).mkQ
        (IsLocalizedModule.mk' f x (gDenom g i))) =
      Parameter.slot (k:=k) (R:=Red k B) (b * i) ((build sep).q (v ^ i • x)) := by
  change Parameter.Quotient.reduction sep (principalComparison g h f
    ((LinearMap.range (f.restrictScalars (O k))).mkQ
      (IsLocalizedModule.mk' f x (gDenom g i)))) = _
  exact (congrArg (Parameter.Quotient.reduction sep)
    (principalComparison_fraction g h f hb i x)).trans
      (Parameter.Quotient.qslot (Ideal.Quotient.mkₐ (O k) (torsion k B)) (b * i) (v ^ i • x))

variable {A R : Type u} [Ring A] [Algebra k A] [Ring R] [Algebra (O k) R]
  [Algebra k R] [IsScalarTower k (O k) R] [IsLocalRing (O k)]
  (F : Parameter k A R) (φ : A ≃ₐ[k] B) (sep : Separated k B)

-- g is the actual image of the source denominator; it is not a shared
-- geometric parameter on the two sides. The right-hand chart can use its own X.
theorem intrinsic_on_transported_fraction
    (hg : algebraMap Z B g = φ (F.g (X : O k))) (i : ℕ) (x : A) :
    reducedPrincipalComparison g h f sep
      ((LinearMap.range (f.restrictScalars (O k))).mkQ
        (IsLocalizedModule.mk' f (φ x) (gDenom g i))) =
      (F.intrinsic (build sep) φ).loc (Parameter.slot (k:=k) (R:=R) i (F.q x)) := by
  let G := build sep
  have ht : algebraMap (O k) Z (X : O k) ∈ (Ideal.span {g}).radical := by
    rw [← h]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨b,hb⟩ := ht
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hb
  have hleft : G.q (algebraMap Z B (algebraMap (O k) Z (X : O k))) =
      Parameter.parameter k (Red k B) := by
    calc
      _ = G.q (algebraMap (O k) B (X : O k)) :=
        congrArg G.q (IsScalarTower.algebraMap_apply (O k) Z B (X : O k)).symm
      _ = _ := G.scalar X
  have hright : G.q (algebraMap Z B g) = F.bar G φ (Parameter.parameter k R) := by
    rw [hg,← F.bar_q G φ (F.g X),F.scalar]
  have heq : (Parameter.parameter k (Red k B)) ^ b =
      F.bar G φ (Parameter.parameter k R) * G.q (algebraMap Z B v) := by
    have eq := congrArg (fun a : Z => G.q (algebraMap Z B a)) hv
    simp only [map_pow,map_mul] at eq
    rwa [hleft,hright] at eq
  let p : Parameter.Step (F.bar G φ) := ⟨b,G.q (algebraMap Z B v),heq⟩
  rw [reducedPrincipalComparison_fraction g h f sep hv]
  change Parameter.slot (k:=k) (R:=Red k B) (b * i) (G.q (v ^ i • φ x)) =
    (F.intrinsic G φ).loc (Parameter.slot (k:=k) (R:=R) i (F.q x))
  rw [F.intrinsic_step G φ rfl p (Parameter.slot (k:=k) (R:=R) i (F.q x)),Parameter.Step.push_slot]
  change Parameter.slot (k:=k) (R:=Red k B) (b * i) (G.q (v ^ i • φ x)) =
    Parameter.slot (k:=k) (R:=Red k B) (b * i) ((G.q (algebraMap Z B v)) ^ i * F.bar G φ (F.q x))
  rw [F.bar_q G φ x]
  simp only [Algebra.smul_def,map_mul,map_pow]

theorem phiSharp_on_transported_fraction
    (hg : algebraMap Z B g = φ (F.g (X : O k))) (c : List A → Omega k R)
    (w : List B) (i : ℕ) (x : A) :
    Omega.unwrap (FixedPhi.Ordinary.push (F.intrinsic (build sep) φ).change c w)
      (reducedPrincipalComparison g h f sep
        ((LinearMap.range (f.restrictScalars (O k))).mkQ
          (IsLocalizedModule.mk' f (φ x) (gDenom g i)))) =
      Omega.unwrap (c (w.map φ.symm)) (Parameter.slot (k:=k) (R:=R) i (F.q x)) := by
  rw [F.phiSharp (build sep) φ c w,intrinsic_on_transported_fraction g h f F φ sep hg,
    LinearEquiv.symm_apply_apply]

#print axioms principalComparison_fraction
#print axioms intrinsic_on_transported_fraction
#print axioms phiSharp_on_transported_fraction
end HigherReconstruction.ResidueDual.Series
