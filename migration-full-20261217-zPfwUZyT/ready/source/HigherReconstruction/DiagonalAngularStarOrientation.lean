import HigherReconstruction.DiagonalAngularStarAnalytic
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

/- At b = 0 every allowable graph is a unique permutation of the star.
   Its sign is a ROW permutation of the angular matrix. The ordered
   domain is not permuted in this calculation. -/
def shifted (π : Equiv.Perm (Slot 0 n)) : Graph 0 n where
  src e := (graph n).src (π e)
  dst e := (graph n).dst (π e)
  proper e := (graph n).proper (π e)
  simple := (graph n).simple.comp π.injective

private theorem graph_ext {G H : Graph 0 n} (a : G.src = H.src) (b : G.dst = H.dst) :
    G = H := by
  cases G
  cases H
  cases a
  cases b
  rfl

theorem unique_shift (G : Graph 0 n) : ∃! π, shifted π = G := by
  have h (e : Slot 0 n) : ∃ f, (graph n).dst f = G.dst e := by
    have ne := G.proper e
    cases t : G.dst e with
    | inl i =>
      rw [t] at ne
      exact (ne (congrArg Sum.inl (by omega))).elim
    | inr i => exact ⟨.inr i,rfl⟩
  choose f hf using h
  have fi : Function.Injective f := by
    intro e d efd
    apply G.simple
    exact Prod.ext (show G.src e = G.src d by omega)
      ((hf e).symm.trans ((congrArg (graph n).dst efd).trans (hf d)))
  let π := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
  have ep : shifted π = G := by
    have ss : (shifted π).src = G.src := funext fun e => by omega
    have et : (shifted π).dst = G.dst := funext hf
    exact graph_ext ss et
  refine ⟨π,ep,?_⟩
  intro ρ hρ
  apply Equiv.ext
  intro e
  apply (graph n).simple
  exact Prod.ext (congrFun (congrArg Graph.src (hρ.trans ep.symm)) e)
    (congrFun (congrArg Graph.dst (hρ.trans ep.symm)) e)

theorem shifted_determinant (π : Equiv.Perm (Slot 0 n)) (x : Chart K 0 n) :
    ((shifted π).rows x).det = (Equiv.Perm.sign π : ℤ) * (∏ i : Fin n, cauchy (x (.inr i))) := by
  change (((graph n).rows x).submatrix π id).det = _
  rw [Matrix.det_permute,determinant]
  rfl

namespace Analytic
variable [LinearOrder K] (A : Analytic K k)

omit [CharZero k] in
theorem negative_integral (b n : ℕ) (f : OpenChart K b n → K) :
    (A.volumes b n).integrate (-f) = -(A.volumes b n).integrate f := by
  simp only [volumes,A.negative,neg_div]

omit [CharZero k] in
theorem shifted_weight (π : Equiv.Perm (Slot 0 n)) :
    (A.volumes 0 n).weight (shifted π) = (Equiv.Perm.sign π : ℤ) * (n.factorial:k)⁻¹ := by
  let f : OpenChart K 0 n → K := fun x => kernel (project x)
  rw [Measure.weight]
  simp only [shifted_determinant]
  have h : (A.volumes 0 n).scalar ((A.volumes 0 n).integrate f) = (n.factorial:k)⁻¹ :=
    A.normalized n
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with d|d
  · simp only [d,Units.val_one,Int.cast_one,one_mul]
    exact h
  · simp only [d,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul]
    change (A.volumes 0 n).scalar ((A.volumes 0 n).integrate (-f)) = _
    rw [negative_integral,map_neg,h]

omit [CharZero k] in
theorem oriented (G : Graph 0 n) :
    ∃! π : Equiv.Perm (Slot 0 n), shifted π = G ∧
      (A.volumes 0 n).weight G = (Equiv.Perm.sign π : ℤ) * (n.factorial:k)⁻¹ := by
  obtain ⟨π,rfl,hu⟩ := unique_shift G
  exact ⟨π,⟨rfl,A.shifted_weight π⟩,fun ρ h => hu ρ h.1⟩

#print axioms unique_shift
#print axioms shifted_determinant
#print axioms shifted_weight
#print axioms oriented
end Analytic

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

