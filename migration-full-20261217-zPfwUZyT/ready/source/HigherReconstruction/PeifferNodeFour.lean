import HigherReconstruction.PeifferNodeBarCount

/-! # Identifying the four coordinates, not merely their cardinalities -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalCoordinateErasure Characteristic.K.Axis
open Characteristic.K.Axis.Residual
universe u w
variable {k : Type u} [Field k]
variable {I : Type u} [Fintype I] [DecidableEq I] {T : Finset I}
  {b : I → MvPowerSeries I k}
  {J : Type w} [Fintype J] {y' z' : J → I} {o : Option I}

structure Marking (b : I → MvPowerSeries I k) where
  e : Axes k ≃ I
  square : b (e (sq k)) = X (e (sq k))
  left : b (e (y k)) = X (e (z k))
  right : b (e (z k)) = 0
  rest : ∀ j, j ≠ s k → erase {e j} (b (e (s k))) = b (e (s k))

def label (k : Type u) (a l t r : I) : Axes k → I
  | none => a
  | some none => l
  | some (some none) => t
  | some (some (some _)) => r

omit [Field k] [Fintype I] [DecidableEq I] in
theorem label_inj {a l t r : I}
    (la : l ≠ a) (ta : t ≠ a) (lt : l ≠ t) (rl : r ≠ l) (rt : r ≠ t) (ra : r ≠ a) :
    Function.Injective (label k a l t r) := by
  rintro (_|(_|(_|⟨⟨⟩⟩))) (_|(_|(_|⟨⟨⟩⟩))) <;>
    simp [label,la,ta,lt,rl,rt,ra,Ne.symm la,Ne.symm ta,Ne.symm lt,
      Ne.symm rl,Ne.symm rt,Ne.symm ra]

omit [Field k] in
theorem pair_exists {a : I} (dim : Fintype.card I = 4)
    (h : Fintype.card (Small.Rest (Characteristic.K.Axis.Residual.axes y' z' (some a))) = 1) :
    Nonempty J := by
  obtain ⟨r,u⟩ := Fintype.card_eq_one_iff.mp h
  by_contra e
  let f : Bool → I := fun v => if v then r.1 else a
  have on : Function.Surjective f := by
    intro i
    by_cases q : i ∈ Characteristic.K.Axis.Residual.axes y' z' (some a)
    · rcases mem_axes.mp q with ⟨j,_⟩|⟨j,_⟩|g
      · exact (e ⟨j⟩).elim
      · exact (e ⟨j⟩).elim
      · exact ⟨false,(Option.some.inj g).symm⟩
    · exact ⟨true,(congrArg Subtype.val (u ⟨i,q⟩)).symm⟩
  have c := Fintype.card_le_of_surjective f on
  rw [dim,Fintype.card_bool] at c
  omega

set_option maxHeartbeats 900000 in
theorem four {B : Hyper.Blocks T b y' z'} (L : Layout B o)
    (dim : Fintype.card I = 4)
    (h : Fintype.card (Small.Rest (Characteristic.K.Axis.Residual.axes y' z' o)) = 1)
    (ho : o.isSome = true) : Nonempty (Marking b) := by
  obtain _|a := o
  · contradiction
  obtain ⟨j⟩ := pair_exists dim h
  obtain ⟨r,_⟩ := Fintype.card_eq_one_iff.mp h
  have out := r.property
  rw [mem_axes] at out
  have e : Function.Injective (label k a (y' j) (z' j) r.1) :=
    label_inj (fun g => L.not_l j (congrArg some g)) (fun g => L.not_r j (congrArg some g))
      (B.apart _ _) (fun g => out (.inl ⟨j,g⟩)) (fun g => out (.inr (.inl ⟨j,g⟩)))
      (fun g => out (.inr (.inr (congrArg some g))))
  let g := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨e,by simp [dim,Axes,Space,Plane,Line]⟩)
  refine ⟨⟨g,L.square a rfl,B.col j,B.zero j,?_⟩⟩
  intro x hx
  apply L.residual _ _ _ r.2
  apply mem_axes.mpr
  rcases x with _|(_|(_|⟨⟨⟩⟩))
  · exact .inr (.inr rfl)
  · exact .inl ⟨j,rfl⟩
  · exact .inr (.inl ⟨j,rfl⟩)
  · exact (hx rfl).elim

#print axioms label_inj
#print axioms pair_exists
#print axioms four
end HigherReconstruction.ResidueDual.Node.Chart

