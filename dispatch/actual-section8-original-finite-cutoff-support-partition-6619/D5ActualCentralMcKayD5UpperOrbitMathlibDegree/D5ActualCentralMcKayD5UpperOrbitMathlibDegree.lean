import D5ActualCentralMcKayD5UpperOrbitDegree
import Mathlib.Data.Finsupp.Weight

/-! The explicit cutoff on the actual two upper variables is precisely
the order-one weight used by Mathlib power-series degree. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

theorem originalD5UpperTotalDegree_eq_finsuppDegree (e : Bool →₀ ℕ) :
    originalD5UpperTotalDegree e = Finsupp.degree e := by
  have h : e = Finsupp.single false (e false) + Finsupp.single true (e true) := by
    apply Finsupp.ext
    intro b
    cases b <;> simp
  symm
  calc
    Finsupp.degree e =
        Finsupp.degree (Finsupp.single false (e false) + Finsupp.single true (e true)) :=
      congrArg Finsupp.degree h
    _ = _ := by simp only [Finsupp.degree_add, Finsupp.degree_single, originalD5UpperTotalDegree]

theorem originalD5UpperTotalDegree_eq_oneWeight (e : Bool →₀ ℕ) :
    originalD5UpperTotalDegree e = Finsupp.weight (fun _ : Bool => (1 : ℕ)) e :=
  (originalD5UpperTotalDegree_eq_finsuppDegree e).trans
    (congrFun (Finsupp.degree_eq_weight_one (σ := Bool) (R := ℕ)) e)

#print axioms originalD5UpperTotalDegree_eq_finsuppDegree
#print axioms originalD5UpperTotalDegree_eq_oneWeight
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
