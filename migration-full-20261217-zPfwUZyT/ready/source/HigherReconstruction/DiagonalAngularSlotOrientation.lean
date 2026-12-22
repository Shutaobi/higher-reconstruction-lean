import HigherReconstruction.DiagonalAngularStarOrientation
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

/- Arbitrary edge reorderings. The determinant sign and the signed
   edge orientation cancel. In particular this does NOT change the chosen
   order of hits at a vertex, or assume hits commute. -/
variable {b : ℕ} {P : Palette k I} (G : Decorated P b n) (π : Equiv.Perm (Slot b n))

def permute : Decorated P b n where
  src e := G.src (π e)
  dst e := G.dst (π e)
  proper e := G.proper (π e)
  simple := G.simple.comp π.injective
  label e := G.label (π e)
  incomingOrder t := (G.incomingOrder t).map π.symm
  distinct t := (G.distinct t).map π.symm.injective
  incidence t e := by
    rw [List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      rw [Equiv.apply_symm_apply]
      exact (G.incidence t f).mp hf
    · intro h
      exact ⟨π e,(G.incidence t (π e)).mpr h,π.symm_apply_apply e⟩
  order := G.order
  unique := G.unique
  complete := G.complete
  prefactor v := (Equiv.Perm.sign π : ℤ) * G.prefactor v

omit [CharZero k] in
theorem permute_flags : (permute G π).flags = G.flags := by
  funext t
  rw [Decorated.flags,Decorated.flags]
  change ((G.incomingOrder t).map π.symm).map (fun e => (G.label (π e)).hit k) = _
  simp [List.map_map,Function.comp_def]

omit [CharZero k] in
theorem permute_sum {V : Type*} [AddCommMonoid V] (f : Label I → V) (i : Fin (b+1)) :
    (∑ e ∈ Finset.univ.filter (fun e => (permute G π).src e = i),
      f ((permute G π).label e)) =
    ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), f (G.label e) := by
  rw [Finset.sum_filter,Finset.sum_filter]
  exact Fintype.sum_equiv π _ _ (fun _ => rfl)

omit [CharZero k] in
theorem permute_binding {js : Fin (b+1) → Weight.Key I} (h : Binding js G) :
    Binding js (permute G π) :=
  ⟨fun e => h.honest (π e),fun i => (permute_sum G π Label.exps i).trans (h.exps i),
    fun i => (permute_sum G π Label.periods i).trans (h.eta i)⟩

omit [CharZero k] in
theorem permute_determinant (x : Chart K b n) :
    ((permute G π).rows x).det = (Equiv.Perm.sign π : ℤ) * (G.rows x).det :=
  Matrix.det_permute π (G.rows x)

namespace Analytic
variable [LinearOrder K] (A : Analytic K k)

omit [CharZero k] in
theorem permute_weight :
    (A.volumes b n).weight (permute G π).toGraph =
      (Equiv.Perm.sign π : ℤ) * (A.volumes b n).weight G.toGraph := by
  rw [Measure.weight,Measure.weight]
  simp only [permute_determinant]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with d|d
  · simp only [d,Units.val_one,Int.cast_one,one_mul]
  · simp only [d,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul]
    change (A.volumes b n).scalar ((A.volumes b n).integrate
      (-(fun x => (G.rows x.val).det))) = _
    rw [negative_integral,map_neg]

omit [CharZero k] in
theorem permute_packet :
    (permute G π).packet (A.volumes b n) = G.packet (A.volumes b n) := by
  rw [Decorated.packet,Decorated.packet,permute_flags,A.permute_weight]
  have h : (fun v => (Equiv.Perm.sign π : ℤ) * (A.volumes b n).weight G.toGraph *
        (permute G π).prefactor v) =
      fun v => (A.volumes b n).weight G.toGraph * G.prefactor v := by
    funext v
    change _ * ((Equiv.Perm.sign π : ℤ) * G.prefactor v) = _
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with d|d <;> simp [d]
  rw [h]
  rfl

#print axioms permute_flags
#print axioms permute_binding
#print axioms permute_determinant
#print axioms permute_weight
#print axioms permute_packet
end Analytic

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

