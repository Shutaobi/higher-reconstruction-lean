import HigherReconstruction.PeifferPSDerivative
import HigherReconstruction.D5GeoSerre

/-! # Coefficientwise derivation and the localized square criterion -/
noncomputable section
namespace HigherReconstruction.SeriesRing.Diff
open D5Contact.Formal.Geometry.Height PowerSeries
universe u
variable {D : Type u} [CommRing D] (d : Diff D)

def entry : PowerSeries D →+ PowerSeries D where
  toFun f := PowerSeries.mk (fun i => d.toAddMonoidHom (coeff i f))
  map_zero' := by
    ext i
    rw [coeff_mk,map_zero,map_zero]
  map_add' f g := by
    ext i
    rw [map_add,coeff_mk,coeff_mk,coeff_mk,map_add,map_add]

theorem entry_coeff (n : ℕ) (x : PowerSeries D) :
    coeff n (entry d x) = d.toAddMonoidHom (coeff n x) :=
  coeff_mk n (fun i => d.toAddMonoidHom (coeff i x))

def inside : Diff (PowerSeries D) where
  toAddMonoidHom := d.entry
  prod f g := by
    ext i
    rw [entry_coeff,coeff_mul,map_sum,map_add,coeff_mul,coeff_mul,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [entry_coeff,entry_coeff,d.prod]

theorem kills_one : d.toAddMonoidHom 1 = 0 := by
  have g := d.prod 1 1
  rw [one_mul,mul_one,one_mul] at g
  exact add_left_cancel (g.symm.trans (add_zero _).symm)

theorem inside_X : (inside d).toAddMonoidHom X = 0 := by
  ext i
  change coeff i (entry d X) = coeff i (0:PowerSeries D)
  rw [entry_coeff]
  rw [coeff_X,map_zero]
  split
  · exact d.kills_one
  · exact map_zero _

theorem inside_C (a : D) : (inside d).toAddMonoidHom (C a) = C (d.toAddMonoidHom a) := by
  ext i
  change coeff i (entry d (C a)) = _
  rw [entry_coeff]
  rw [coeff_C,coeff_C]
  split
  · rfl
  · exact map_zero _

theorem square (p : Ideal D) {x : D} (hx : x ∈ p^2) : d.toAddMonoidHom x ∈ p := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [d.prod]
    exact p.add_mem (p.mul_mem_left _ hb) (p.mul_mem_right _ ha)
  · intro a b ha hb
    rw [map_add]
    exact p.add_mem ha hb

theorem at_square {p : Ideal D} (hp : p.IsPrime) {x : D}
    (hx : x ∈ p) (h : At p (p^2) x) : d.toAddMonoidHom x ∈ p := by
  obtain ⟨u,hu,e⟩ := h
  have g := d.square _ e
  rw [d.prod] at g
  exact (hp.mem_or_mem ((p.add_mem_iff_right (p.mul_mem_left _ hx)).mp g)).resolve_left hu

#print axioms inside
#print axioms at_square
end HigherReconstruction.SeriesRing.Diff
