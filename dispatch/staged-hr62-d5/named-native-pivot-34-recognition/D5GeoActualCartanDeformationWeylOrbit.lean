import D5GeoActualCartanDeformationEvenSigned
import D5GeoActualCartanWeylFibrePolynomial
import HigherReconstruction.D5GeoNormalizer

/-! Pointwise separation by the actual linear Weyl action.
The witness is the existing WeylMap on Vec K, not an
identification of an analytic or categorical quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

universe u v
variable {K : Type u} [Field K]

def actualD5SignedCoordinateAction (p : Equiv.Perm Index) (e : Vec K)
    (he : ∀ i, e i ^ 2 = 1) : GL K where
  toFun v j := e (p.symm j) * v (p.symm j)
  invFun v i := e i * v (p i)
  left_inv v := by
    funext i
    change e i * (e (p.symm (p i)) * v (p.symm (p i))) = v i
    rw [p.symm_apply_apply, ← mul_assoc, ← pow_two, he, one_mul]
  right_inv v := by
    funext j
    change e (p.symm j) * (e (p.symm j) * v (p (p.symm j))) = v j
    rw [p.apply_symm_apply, ← mul_assoc, ← pow_two, he, one_mul]
  map_add' v w := by
    funext j
    change e (p.symm j) * (v (p.symm j) + w (p.symm j)) =
      e (p.symm j) * v (p.symm j) + e (p.symm j) * w (p.symm j)
    exact mul_add _ _ _
  map_smul' a v := by
    funext j
    change e (p.symm j) * (a * v (p.symm j)) = a * (e (p.symm j) * v (p.symm j))
    exact mul_left_comm _ _ _

theorem actualD5SignedCoordinateAction_read (p : Equiv.Perm Index) (e : Vec K)
    (he : ∀ i, e i ^ 2 = 1) (v : Vec K) (i : Index) :
    actualD5SignedCoordinateAction p e he v (p i) = e i * v i := by
  change e (p.symm (p i)) * v (p.symm (p i)) = e i * v i
  rw [p.symm_apply_apply]

theorem actualD5SignedCoordinateAction_basis (p : Equiv.Perm Index) (e : Vec K)
    (he : ∀ i, e i ^ 2 = 1) (i : Index) :
    actualD5SignedCoordinateAction p e he (basis i) = e i • basis (p i) := by
  funext j
  change e (p.symm j) * (basis i : Vec K) (p.symm j) = e i * (basis (p i) : Vec K) j
  by_cases hj : j = p i
  · subst j
    simp only [p.symm_apply_apply, basis_eq]
  · have hi : p.symm j ≠ i := by
      intro h
      exact hj ((p.apply_symm_apply j).symm.trans (congrArg p h))
    simp only [basis, if_neg hi, if_neg hj, mul_zero]

theorem actualD5DeformationCoordinates_eq_actual_weyl_orbit {b c : Vec K}
    (h : actualD5DeformationCoordinates b = actualD5DeformationCoordinates c) :
    ∃ w : GL K, WeylMap w ∧ w b = c := by
  obtain ⟨p, e, he, hprod, hread⟩ := actualD5DeformationCoordinates_eq_even_signed_permutation h
  refine ⟨actualD5SignedCoordinateAction p e he,
    ⟨p, e, he, hprod, actualD5SignedCoordinateAction_basis p e he⟩, ?_⟩
  funext j
  obtain ⟨i, rfl⟩ := p.surjective j
  exact (actualD5SignedCoordinateAction_read p e he b i).trans (hread i).symm

namespace QuotientMap
theorem actualD5DeformationCoordinates_eq_proj {B : Type v} (Q : QuotientMap K B)
    {b c : Vec K} (h : actualD5DeformationCoordinates b = actualD5DeformationCoordinates c) :
    Q.proj b = Q.proj c :=
  (Q.fibres b c).mpr (actualD5DeformationCoordinates_eq_actual_weyl_orbit h)

#print axioms actualD5DeformationCoordinates_eq_proj
end QuotientMap

#print axioms actualD5SignedCoordinateAction_read
#print axioms actualD5SignedCoordinateAction_basis
#print axioms actualD5DeformationCoordinates_eq_actual_weyl_orbit
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
