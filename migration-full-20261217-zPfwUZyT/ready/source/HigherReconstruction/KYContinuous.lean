import HigherReconstruction.GKCompare

/-!
# Every homomorphism between completions preserves the entire filtration
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

omit [Fintype K] in
theorem same_origin (f : Free k J →ₐ[k] Free k K) (x : Free k J) :
    augFree k K (f x) = augFree k J x := by
  by_contra hn
  have hu : IsUnit (x - algebraMap k (Free k J) (augFree k K (f x))) := by
    apply free_unit
    rw [map_sub,AlgHom.commutes]
    exact sub_ne_zero.mpr (Ne.symm hn)
  have he := (hu.map f).map (augFree k K)
  rw [map_sub,AlgHom.commutes,map_sub,AlgHom.commutes] at he
  change IsUnit (augFree k K (f x) - augFree k K (f x)) at he
  rw [sub_self] at he
  exact not_isUnit_zero he

omit [Fintype K] in
theorem positive (f : Free k J →ₐ[k] Free k K) (a : J) : Van 1 (f (letter k a)) := by
  rw [Van.one,same_origin]
  exact Van.one.mp (letter_order _ _)

theorem order_map (f : Free k J →ₐ[k] Free k K) {n : ℕ}
    {x : Free k J} (h : Van n x) : Van n (f x) := ordered (positive f) h

theorem equal_on_letters {f g : Free k J →ₐ[k] Free k K}
    (h : ∀ a, f (letter k a) = g (letter k a)) : f = g :=
  AlgHom.ext (agree (p:=g) (q:=f) sep_free
    (fun a => (free_radical _).mpr (positive g a)) h)

def rename (k : Type u) [Field k] (l : J → K) : Free k J →ₐ[k] Free k K :=
  hom (f:=fun a => letter k (l a)) (fun _ => letter_order _ _)

theorem rename_letter (k : Type u) [Field k] (l : J → K) (a : J) :
    rename k l (letter k a) = letter k (l a) := hom_letter _ _

theorem rename_mono (k : Type u) [Field k] (l : J → K) (u : List J) :
    rename k l (mono k u) = mono k (u.map l) := by
  induction u with
  | nil => exact map_one _
  | cons a u ih => rw [mono_cons,map_mul,rename_letter,ih,List.map_cons,mono_cons]

#print axioms order_map
#print axioms equal_on_letters
#print axioms rename_mono
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
