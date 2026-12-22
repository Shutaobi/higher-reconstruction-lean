import HigherReconstruction.PeifferNodeFlagMany

/-! # Read four ambient variables from Krull dimension, not from a field of the input

For a threefold domain, the opposite strict quotients constructed above
leave exactly one hyperbolic pair, hence the actual four directions. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open PrimeGrowth Characteristic.K.Axis.Residual Characteristic.K.HExt.Polar
universe u
variable {k I J U : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J]
  (A : Data k I J)
  [CommRing U] [Algebra k U] [IsDomain U]
  (e : U ≃ₐ[k] TargetRing A.potential) (dim : Three U)
set_option maxHeartbeats 2100000

include e dim
theorem one_pair (r : Fintype.card A.residual = 1) {a : I} (t : A.o = some a) :
    ∃ j : J, ∀ l : J, l = j := by
  haveI := fixed_domain k
  have h := node_dimension k
  have ne : Nonempty J := by
    by_contra n
    have p := (too_few A t r n).transport (full k).toRingEquiv e.symm.toRingEquiv
    exact p.impossible h.2 dim.1
  obtain ⟨j⟩ := ne
  refine ⟨j,fun l => ?_⟩
  by_contra n
  have p := (too_many A t n).transport e.toRingEquiv (full k).symm.toRingEquiv
  exact p.impossible dim.2 h.1

theorem count_four (r : Fintype.card A.residual = 1) (o : A.o.isSome = true) :
    Fintype.card I = 4 := by
  obtain ⟨a,t⟩ : ∃ a, A.o = some a := by
    cases h : A.o with
    | none => simp [h] at o
    | some a => exact ⟨a,rfl⟩
  obtain ⟨j,unique⟩ := one_pair A e dim r t
  obtain ⟨v,p⟩ := Fintype.card_eq_one_iff.mp r
  have out := v.property
  rw [mem_axes] at out
  let f := label k a (A.y j) (A.w j) v.1
  have inj : Function.Injective f :=
    label_inj (fun g => A.coord.noLeft j ((congrArg some g).trans t.symm))
      (fun g => A.coord.noRight j ((congrArg some g).trans t.symm)) (A.coord.apart _ _)
      (fun g => out (.inl ⟨j,g⟩)) (fun g => out (.inr (.inl ⟨j,g⟩)))
      (fun g => out (.inr (.inr ((congrArg some g).trans t.symm))))
  have onto : Function.Surjective f := by
    intro i
    by_cases q : i ∈ Characteristic.K.Axis.Residual.axes A.y A.w A.o
    · rcases mem_axes.mp q with ⟨l,u⟩|⟨l,u⟩|u
      · rw [unique l] at u
        exact ⟨y k,u.symm⟩
      · rw [unique l] at u
        exact ⟨z k,u.symm⟩
      · exact ⟨sq k,(Option.some.inj (u.trans t)).symm⟩
    · exact ⟨s k,(congrArg Subtype.val (p ⟨i,q⟩)).symm⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)]
  simp [Axes,Space,Plane,Line]

#print axioms one_pair
#print axioms count_four
end HigherReconstruction.ResidueDual.Node.Chart

