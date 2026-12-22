import HigherReconstruction.D5GeoBack

/-! # Dropping the first arrow reduces joint order by at most one -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

variable {a : Weyl.Vec (Base K)}

theorem strip_high (j : Edge) {p : P K} {r : ℕ} (hp : p ∈ F K r) :
    lstrip j p ∈ F K (r-1) := by
  rw [F_iff]
  intro i w m hm
  change PowerSeries.coeff m (if i=src (rev j) then
    coeff (R:=Base K) (src j) (j::w) p else 0) = 0
  split
  · exact (F_iff _ _).mp hp _ _ _ (by rw [List.length_cons];omega)
  · exact map_zero _

theorem split_high {z : Space a} {r : ℕ} (h : z ∈ depth a r) :
    ∃ (f : V → Base K) (u : Edge → Space a), Deep a (r-1) u ∧
      z = (∑ i, f i • vertex a i) + ∑ j, standard a j * u j := by
  obtain ⟨p,hp,rfl⟩ := (mem_cut _ _ _ _).mp h
  refine ⟨fun i => coeff (R:=Base K) i [] p,
    fun j => π (ideal K) a (lstrip j p),
    fun j => (mem_cut _ _ _ _).mpr ⟨_,strip_high j hp,rfl⟩,?_⟩
  have e := congrArg (π (ideal K) a) (decomposition p)
  simp only [map_add,map_sum,map_smul,map_mul] at e
  exact e


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
