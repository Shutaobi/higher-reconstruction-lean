import HigherReconstruction.PeifferNodeSkew

/-! # Actual completed power series reflection fixing one variable

We write the three-variable power series ring as k[[s]][[b]][[a]].
All elements are arbitrary families, not polynomials or bounded jets.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries
universe u
variable {k : Type u} [Field k]

abbrev Triple (k : Type u) [Field k] := PowerSeries (PowerSeries (O k))

def negBoth (k : Type u) [Field k] : Triple k →+* Triple k :=
  (PowerSeries.map (rescale (-1 : O k))).comp (rescale (-1 : PowerSeries (O k)))

theorem neg_coeff (x : Triple k) (n : ℕ) :
    coeff n (negBoth k x) = (-1:PowerSeries (O k))^n * rescale (-1) (coeff n x) := by
  rw [negBoth,RingHom.comp_apply,coeff_map,coeff_rescale,map_mul,map_pow,map_neg,map_one]

theorem neg_negBoth : Function.Involutive (negBoth k) := by
  intro x
  ext n : 1
  rw [neg_coeff,neg_coeff,map_mul,map_pow,map_neg,map_one,rescale_rescale,
    ←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
    neg_mul_neg,one_mul,rescale_one,RingHom.id_apply]

theorem rescale_constant {R : Type u} [CommRing R] (t x : R) :
    rescale t (C x) = C x := by
  ext n
  rw [coeff_rescale,coeff_C]
  split
  · subst n; rw [pow_zero,one_mul]
  · rw [mul_zero]

theorem neg_C (x : PowerSeries (O k)) : negBoth k (C x) = C (rescale (-1) x) := by
  rw [negBoth,RingHom.comp_apply,rescale_constant,map_C]

theorem neg_X : negBoth k X = -X := by
  rw [negBoth,RingHom.comp_apply,rescale_neg_one_X,map_neg,map_X]

def restrictLine (k : Type u) [Field k] : Triple k →ₐ[k] O k :=
  { constantCoeff.comp constantCoeff with
    commutes' := by
      intro c
      change constantCoeff (constantCoeff (C (C (algebraMap k (O k) c)))) = _
      rw [constantCoeff_C,constantCoeff_C] }

def includeLine (k : Type u) [Field k] : O k →ₐ[k] Triple k :=
  { C.comp C with
    commutes' := by
      intro c
      change C (C (algebraMap k (O k) c)) = algebraMap k (Triple k) c
      rw [PowerSeries.algebraMap_apply (R:=k) (A:=PowerSeries (O k)),
          PowerSeries.algebraMap_apply (R:=k) (A:=O k)] }

theorem line_invariant (x : Triple k) : restrictLine k (negBoth k x) = restrictLine k x := by
  change constantCoeff (constantCoeff (negBoth k x)) = constantCoeff (constantCoeff x)
  rw [← coeff_zero_eq_constantCoeff_apply (negBoth k x),neg_coeff,pow_zero,one_mul,
    ← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
    coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply]

theorem line_kernel (x : Triple k) (h : restrictLine k x = 0) :
    ∃ u v, x = X*u+C X*v := by
  change constantCoeff (constantCoeff x) = 0 at h
  obtain ⟨f,hf⟩ := X_dvd_iff.mpr h
  refine ⟨mk fun n => coeff (n+1) x,C f,?_⟩
  exact (eq_X_mul_shift_add_const x).trans (by rw [hf,map_mul])

def reflection (k : Type u) [Field k] : Reflection k (Triple k) where
  σ := {
    toFun := negBoth k
    invFun := negBoth k
    left_inv := neg_negBoth
    right_inv := neg_negBoth
    map_mul' := map_mul _
    map_add' := map_add _
    commutes' := by
      intro c
      rw [PowerSeries.algebraMap_apply,PowerSeries.algebraMap_apply (A:=O k),
        neg_C,rescale_constant] }
  involutive := neg_negBoth
  a := X
  b := C X
  neg_a := neg_X
  neg_b := by
    change negBoth k (C X) = -C X
    rw [neg_C,rescale_neg_one_X,map_neg]
  eval := restrictLine k
  embed := includeLine k
  cancel x := by
    change constantCoeff (constantCoeff (C (C x))) = x
    rw [constantCoeff_C,constantCoeff_C]
  invariant := line_invariant
  kernel := line_kernel

#print axioms reflection
end HigherReconstruction.ResidueDual.Node
