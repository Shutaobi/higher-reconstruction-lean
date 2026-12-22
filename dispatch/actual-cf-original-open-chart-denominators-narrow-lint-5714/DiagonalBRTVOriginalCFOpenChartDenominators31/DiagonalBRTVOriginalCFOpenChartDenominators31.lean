import HigherReconstruction.HRMarkedCFPrintedAngleRows31
import Mathlib.Algebra.Order.Ring.Basic

/-! Both denominators in the actual printed angle form are positive
at every edge of the same open configuration chart. The only
real-order input is the ordinary ordered-field arithmetic; no
integrator or second configuration model is involved. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}

private theorem cfRadius_pos_of_ne_zero31 {z : K × K} (h : z ≠ 0) : 0 < radius z := by
  rcases z with ⟨u,v⟩
  change 0 < u*u + v*v
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv => h (Prod.ext hu hv)
    rw [hu,zero_mul,zero_add]
    simpa only [pow_two] using (sq_pos_of_ne_zero (a:=v) hv)
  · exact add_pos_of_pos_of_nonneg
      (by simpa only [pow_two] using (sq_pos_of_ne_zero (a:=u) hu)) (mul_self_nonneg v)

omit [IsStrictOrderedRing K] in
private theorem cfPoint_ne_aerial_of_proper31 (x : OpenChart K b m) (i : Fin (b+1)) (t : Vertex b m)
    (h : t ≠ Sum.inl i) : point x.val t ≠ aerial x.val i := by
  cases t with
  | inl j =>
    intro he
    change aerial x.val j = aerial x.val i at he
    exact h (congrArg (fun q : Fin (b+1) => (Sum.inl q : Vertex b m)) (x.property.2.1 he))
  | inr j =>
    intro he
    have hv : (0:K) = (aerial x.val i).2 := congrArg Prod.snd he
    exact (ne_of_gt (x.property.1 i)) hv.symm

private theorem cfBarAerial_ne_point31 (x : OpenChart K b m) (i : Fin (b+1)) (t : Vertex b m) :
    bar (aerial x.val i) ≠ point x.val t := by
  intro he
  have hp : 0 ≤ (point x.val t).2 := by
    cases t with
    | inl j => exact (x.property.1 j).le
    | inr j => exact le_rfl
  have hb : (bar (aerial x.val i)).2 < 0 := by
    change -(aerial x.val i).2 < 0
    exact neg_neg_of_pos (x.property.1 i)
  have h := congrArg Prod.snd he
  rw [h] at hb
  exact (not_lt_of_ge hp) hb

theorem printedCF_directRadius_pos31 (G : Graph b m) (x : OpenChart K b m) (e : Slot b m) :
    0 < radius (aerial x.val (G.src e) - point x.val (G.dst e)) :=
  cfRadius_pos_of_ne_zero31 (sub_ne_zero.mpr (fun h =>
    cfPoint_ne_aerial_of_proper31 x (G.src e) (G.dst e) (G.proper e) h.symm))

theorem printedCF_reflectedRadius_pos31 (G : Graph b m) (x : OpenChart K b m) (e : Slot b m) :
    0 < radius (bar (aerial x.val (G.src e)) - point x.val (G.dst e)) :=
  cfRadius_pos_of_ne_zero31 (sub_ne_zero.mpr (cfBarAerial_ne_point31 x (G.src e) (G.dst e)))

#print axioms printedCF_directRadius_pos31
#print axioms printedCF_reflectedRadius_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
