import HigherReconstruction.PeifferNodeFlagQuotient
import HigherReconstruction.PeifferNodeSquareQuotient

/-! # Exclude zero hyperbolic pairs after reading one residual and the square

Only two variables could then occur.  Any such hypersurface is a proper
quotient of the node: retain its y,s axes and set z and the square to zero. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open PrimeGrowth MvPowerSeries Characteristic.K.Axis.Residual Characteristic.K.HExt.Polar
universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J]
  (A : Data k I J)
set_option maxHeartbeats 1400000

theorem too_few {a : I} (t : A.o = some a)
    (r : Fintype.card A.residual = 1) (n : ¬ Nonempty J) :
    Drops (QuadRing k) (TargetRing A.potential) := by
  obtain ⟨v,uniq⟩ := Fintype.card_eq_one_iff.mp r
  have other {i : I} (h : i ≠ a) : i = v.1 := by
    have out : i ∉ Characteristic.K.Axis.Residual.axes A.y A.w A.o := by
      rw [mem_axes,t]
      rintro (⟨j,_⟩|⟨j,_⟩|e)
      · exact n ⟨j⟩
      · exact n ⟨j⟩
      · exact h (Option.some.inj e)
    exact congrArg Subtype.val (uniq ⟨i,out⟩)
  let f : I ↪ Axes k := {
    toFun := fun i => if i = a then y k else s k
    inj' := by
      intro i j e
      by_cases hi : i=a <;> by_cases hj : j=a
      · exact hi.trans hj.symm
      · simp [hi,hj,y,s] at e
      · simp [hi,hj,y,s] at e
      · exact (other hi).trans (other hj).symm }
  have wz (i : I) : f i ≠ z k := by
    change (if i = a then y k else s k) ≠ z k
    split <;> simp [y,s,z]
  have ww (i : I) : f i ≠ sq k := by
    change (if i = a then y k else s k) ≠ sq k
    split <;> simp [y,s,sq]
  apply drop_quotient f (point k).h _ wz
  change dropMap k f (quad k) ∈ _
  rw [quad,map_add,map_mul,map_mul,erase_var k f _ wz,erase_var k f _ ww,
    mul_zero,mul_zero,zero_add]
  exact Ideal.zero_mem _

#print axioms too_few
end HigherReconstruction.ResidueDual.Node.Chart

