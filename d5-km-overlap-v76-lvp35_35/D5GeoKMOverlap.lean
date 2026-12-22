import HigherReconstruction.D5GeoAffine
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Powerset

/-! The literal reciprocal chart ring maps of the first D₅ blow-up.
No assertion about a nonfree frame or a scheme gluing theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
open Polynomial (C X)
universe u

structure Side (R : Type u) where
  a : R
  b : R
  c : R
  e : R

variable {R : Type u} [CommRing R]

def Side.rev (d : Side R) : Side R := ⟨d.b,d.a,d.e,d.c⟩

private theorem Side.rev_rev (d : Side R) : d.rev.rev = d := by
  cases d
  rfl

def relations (d : Side R) : Ideal (Polynomial R) :=
  Ideal.span ({C d.a - X * C d.b, X * C d.c + C d.e} : Set (Polynomial R))

abbrev Chart (d : Side R) := Polynomial R ⧸ relations d

def coord (d : Side R) : Chart d := Ideal.Quotient.mk _ X

abbrev Overlap (d : Side R) := Localization.Away (coord d)

def image (d : Side R) : Polynomial R →+* Overlap d :=
  (algebraMap (Chart d) (Overlap d)).comp (Ideal.Quotient.mk _)

def coeff (d : Side R) (r : R) : Overlap d := image d (C r)
def gen (d : Side R) : Overlap d := image d X

def recipGen (d : Side R) : Overlap d :=
  IsLocalization.Away.invSelf (S:=Overlap d) (coord d)

theorem gen_recip (d : Side R) : gen d * recipGen d = 1 :=
  IsLocalization.Away.mul_invSelf (S:=Overlap d) (coord d)

theorem recip_gen (d : Side R) : recipGen d * gen d = 1 := by
  rw [mul_comm, gen_recip]

private theorem image_zero (d : Side R) {f : Polynomial R} (h : f ∈ relations d) :
    image d f = 0 := by
  rw [image, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

theorem relation₁ (d : Side R) : coeff d d.a - gen d * coeff d d.b = 0 := by
  have h : C d.a - X * C d.b ∈ relations d := Ideal.subset_span (by simp)
  simpa only [coeff,gen,map_sub,map_mul] using image_zero d h

theorem relation₂ (d : Side R) : gen d * coeff d d.c + coeff d d.e = 0 := by
  have h : X * C d.c + C d.e ∈ relations d := Ideal.subset_span (by simp)
  simpa only [coeff,gen,map_add,map_mul] using image_zero d h

def polynomialToOther (d : Side R) : Polynomial R →+* Overlap d.rev :=
  Polynomial.eval₂RingHom ((image d.rev).comp C) (recipGen d.rev)

theorem polynomialToOther_C (d : Side R) (r : R) :
    polynomialToOther d (C r) = coeff d.rev r := by
  simp only [polynomialToOther,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    RingHom.comp_apply,coeff]

theorem polynomialToOther_X (d : Side R) :
    polynomialToOther d X = recipGen d.rev := by
  simp only [polynomialToOther,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]

private theorem relations_killed (d : Side R) :
    relations d ≤ RingHom.ker (polynomialToOther d) := by
  refine Ideal.span_le.mpr ?_
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · apply RingHom.mem_ker.mpr
    change polynomialToOther d (C d.a - X * C d.b) = 0
    simp only [map_sub,map_mul,polynomialToOther_C,polynomialToOther_X]
    have hb : coeff d.rev d.b = gen d.rev * coeff d.rev d.a :=
      sub_eq_zero.mp (relation₁ d.rev)
    rw [hb,← mul_assoc,recip_gen,one_mul,sub_self]
  · apply RingHom.mem_ker.mpr
    change polynomialToOther d (X * C d.c + C d.e) = 0
    simp only [map_add,map_mul,polynomialToOther_C,polynomialToOther_X]
    have h := congrArg (fun x => recipGen d.rev * x) (relation₂ d.rev)
    change recipGen d.rev * (gen d.rev * coeff d.rev d.e + coeff d.rev d.c) =
      recipGen d.rev * 0 at h
    rw [mul_add,← mul_assoc,recip_gen,one_mul,mul_zero] at h
    exact (add_comm _ _).trans h

def chartToOther (d : Side R) : Chart d →+* Overlap d.rev :=
  Ideal.Quotient.lift (relations d) (polynomialToOther d)
    fun _ h => RingHom.mem_ker.mp (relations_killed d h)

theorem chartToOther_coord (d : Side R) : chartToOther d (coord d) = recipGen d.rev := by
  change (Ideal.Quotient.lift (relations d) (polynomialToOther d)
    (fun _ h => RingHom.mem_ker.mp (relations_killed d h)))
    (Ideal.Quotient.mk (relations d) X) = recipGen d.rev
  simpa only [Ideal.Quotient.lift_mk] using (polynomialToOther_X d)

private theorem chartToOther_unit (d : Side R) : IsUnit (chartToOther d (coord d)) := by
  rw [chartToOther_coord]
  exact isUnit_of_mul_eq_one _ _ (recip_gen d.rev)

def overlapToOther (d : Side R) : Overlap d →+* Overlap d.rev :=
  IsLocalization.Away.lift (S:=Overlap d) (g:=chartToOther d) (coord d) (chartToOther_unit d)

theorem overlapToOther_image (d : Side R) (f : Polynomial R) :
    overlapToOther d (image d f) = polynomialToOther d f :=
  (IsLocalization.Away.lift_eq (S:=Overlap d) (g:=chartToOther d) (coord d)
    (chartToOther_unit d) (Ideal.Quotient.mk (relations d) f)).trans (by rfl)

theorem overlapToOther_coeff (d : Side R) (r : R) :
    overlapToOther d (coeff d r) = coeff d.rev r := by
  rw [coeff,overlapToOther_image,polynomialToOther_C]

theorem overlapToOther_gen (d : Side R) : overlapToOther d (gen d) = recipGen d.rev := by
  rw [gen,overlapToOther_image,polynomialToOther_X]

theorem overlapToOther_recip (d : Side R) : overlapToOther d (recipGen d) = gen d.rev := by
  have h := congrArg (overlapToOther d) (gen_recip d)
  rw [map_mul,map_one,overlapToOther_gen] at h
  calc
    overlapToOther d (recipGen d) =
        gen d.rev * (recipGen d.rev * overlapToOther d (recipGen d)) := by
          rw [← mul_assoc,gen_recip,one_mul]
    _ = gen d.rev := by rw [h,mul_one]

theorem overlapToOther_twice (d : Side R) :
    (overlapToOther d.rev).comp (overlapToOther d) = RingHom.id (Overlap d) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coord d))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change overlapToOther d.rev (overlapToOther d (coeff d r)) = coeff d r
    rw [overlapToOther_coeff,overlapToOther_coeff,Side.rev_rev]
  · change overlapToOther d.rev (overlapToOther d (gen d)) = gen d
    rw [overlapToOther_gen,overlapToOther_recip,Side.rev_rev]

def reciprocal (d : Side R) : Overlap d ≃+* Overlap d.rev :=
  RingEquiv.ofHomInv (overlapToOther d) (overlapToOther d.rev)
    (overlapToOther_twice d) (overlapToOther_twice d.rev)

section Actual
variable {K : Type u} [Field K]

def elementary {c : K} (b : Fin 5 → Local.BaseRing c) (n : ℕ) : Local.BaseRing c :=
  ∑ I ∈ (Finset.univ : Finset (Fin 5)).powersetCard n, ∏ j ∈ I, b j

def actual (c : K) (i : {k : K // k^2 = -1}) : Side (Local.BaseRing c) :=
  let q : S K →+* Local.BaseRing c := Ideal.Quotient.mk (Local.equation c)
  let xa := q (MvPowerSeries.C i.val * MvPowerSeries.X V.x)
  let ya := -q (MvPowerSeries.X V.z)
  let za := -q (MvPowerSeries.X V.y)
  let b (j : Fin 5) := q (Weyl.surfaceArc c j)
  let p := za^2 - elementary (c:=c) b 2 * za + elementary (c:=c) b 4
  let s := elementary (c:=c) b 1 * za - elementary (c:=c) b 3
  ⟨xa-p, ya-s, xa+p, za*(ya+s)+2*Weyl.orbitProduct b⟩

def actualOverlap (c : K) (i : {k : K // k^2 = -1}) :
    Overlap (actual c i) ≃+* Overlap (actual c i).rev :=
  reciprocal (actual c i)

theorem actualOverlap_coeff (c : K) (i : {k : K // k^2 = -1}) (r : Local.BaseRing c) :
    actualOverlap c i (coeff (actual c i) r) = coeff (actual c i).rev r :=
  overlapToOther_coeff (actual c i) r

theorem actualOverlap_gen (c : K) (i : {k : K // k^2 = -1}) :
    actualOverlap c i (gen (actual c i)) = recipGen (actual c i).rev :=
  overlapToOther_gen (actual c i)

end Actual

#print axioms actualOverlap
#print axioms actualOverlap_coeff
#print axioms actualOverlap_gen

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
