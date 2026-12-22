import HigherReconstruction.PeifferNodeFlagFew

/-! # Two pairs yield a proper quotient onto the full node

Keep the first pair, the square, and one coordinate of the second
pair. Kill its partner and every residual direction. This is a
surjective map of the actual completed hypersurface algebras. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open PrimeGrowth MvPowerSeries Characteristic.K.Axis.Residual Characteristic.K.HExt.Polar
universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J]
  (A : Data k I J)
set_option maxHeartbeats 1800000

omit [CharZero k] in
theorem drop_residual (f : Axes k ↪ I)
    (inside : ∀ i, f i ∈ Characteristic.K.Axis.Residual.axes A.y A.w A.o) :
    dropMap k f (Small.inlineP k (Characteristic.K.Axis.Residual.axes A.y A.w A.o) A.h) = 0 := by
  have seed : ∑ i : A.residual, X i * A.seed i = A.h := A.seed_splits
  rw [←seed,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have outside (j : Axes k) : f j ≠ i.val := fun e => i.property (e ▸ inside j)
  rw [map_mul,map_mul,Small.inlineP,substAlgHom_X,Small.variablesIn,erase_var k f _ outside,zero_mul]

theorem too_many {a : I} (t : A.o = some a) {j l : J} (d : j ≠ l) :
    Drops (TargetRing A.potential) (QuadRing k) := by
  let f : Axes k ↪ I := ⟨label k a (A.y j) (A.w j) (A.y l),label_inj
    (fun e => A.coord.noLeft j ((congrArg some e).trans t.symm))
    (fun e => A.coord.noRight j ((congrArg some e).trans t.symm))
    (A.coord.apart j j) (fun e => d (A.coord.left e.symm)) (A.coord.apart l j)
    (fun e => A.coord.noLeft l ((congrArg some e).trans t.symm))⟩
  have out {m : J} (e : j ≠ m) (i : Axes k) : f i ≠ A.w m := by
    rcases i with _|(_|(_|⟨⟨⟩⟩))
    · intro g
      exact A.coord.noRight m ((congrArg some g.symm).trans t.symm)
    · exact A.coord.apart j m
    · exact fun g => e (A.coord.right g)
    · exact A.coord.apart l m
  have inc (i : Axes k) : f i ∈ Characteristic.K.Axis.Residual.axes A.y A.w A.o := by
    rcases i with _|(_|(_|⟨⟨⟩⟩))
    · exact sq_ax t.symm
    · exact left_ax j
    · exact right_ax j
    · exact left_ax l
  have q : dropMap k f A.potential = quad k := by
    have ex : dropMap k f (Characteristic.K.HExt.Polar.quadratic k A.o) =
        X (sq k) * X (sq k) := by
      rw [t,Characteristic.K.HExt.Polar.quadratic,map_mul]
      exact congrArg₂ (· * ·) (keep_var k f (sq k)) (keep_var k f (sq k))
    rw [Data.potential,splitF,map_add,map_add,map_sum,drop_residual A f inc,add_zero,ex,
      Finset.sum_eq_single j]
    · rw [map_mul]
      exact congrArg (· + X (sq k) * X (sq k))
        (congrArg₂ (· * ·) (keep_var k f (y k)) (keep_var k f (z k)))
    · intro m _ e
      rw [map_mul,erase_var k f _ (out e.symm),mul_zero]
    · simp
  apply drop_quotient (F:=A.potential) (G:=quad k) f A.chart.h _ (out d)
  rw [q]
  exact Ideal.subset_span (Set.mem_singleton _)

#print axioms drop_residual
#print axioms too_many
end HigherReconstruction.ResidueDual.Node.Chart

