import HigherReconstruction.HRMarkedCFActualArcCoord31

/-! The signed target update remains homogeneous in the same original
Laurent bidegree. Separately the Euler dual stock subtracts exactly the
true degree 1−ε when that actual source colour is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b m : ℕ}
set_option maxHeartbeats 1550000

theorem cfActualArcCoord_rated31 (P : Palette k I) (a : Arc b m) (r : Option I)
    {d : Vertex b m → ℤ} {x : Inputs (Vertex b m) k I} (hx : Rated d x) :
    Rated (cfActualArcBody31 a r d) (cfActualArcCoord31 P a r x) := by
  intro v
  obtain ⟨p,h⟩ := hx v
  by_cases hv : a.2=v
  · rw [cfActualArcCoord31,if_pos hv,cfActualArcBody31,if_pos hv]
    have hr := Angle.Hom.hit P h (flag r)
    have e : (d v,p)+(flag r).shift = (d v-axisDegree r,p+(flag r).shift.2) := by
      ext <;> cases r <;> simp [axisDegree,flag,Label.shift] <;> omega
    rw [e] at hr
    exact ⟨_,hr⟩
  · simp only [cfActualArcCoord31,if_neg hv,cfActualArcBody31,sub_zero]
    exact ⟨p,h⟩

omit [Fintype I] [DecidableEq I] in
theorem cfActualArcDuals_spend31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (hs : 0<s (a.1,r)) (v : Vertex b m) :
    duals (remaining s (a.1,r)) v = duals s v -
      if (Sum.inl a.1 : Vertex b m) = v then 1-axisDegree r else 0 := by
  cases v with
  | inl i =>
    by_cases he : a.1=i
    · subst i
      cases r with
      | none => simp [duals,remaining,axisDegree]; omega
      | some j => simp [duals,remaining,axisDegree]
    · simp [duals,remaining,he,Ne.symm he]
  | inr i => simp [duals]

#print axioms cfActualArcCoord_rated31
#print axioms cfActualArcDuals_spend31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
