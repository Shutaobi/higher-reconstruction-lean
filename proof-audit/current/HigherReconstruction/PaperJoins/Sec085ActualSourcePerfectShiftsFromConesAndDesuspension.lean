import HigherReconstruction.HHPeriodTriangles

/-! The cone convention of the actual source already supplies positive
suspensions. Thus only desuspension, on this source rather than on the
idempotent-completed target, must be read from the true dg module shift. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v
variable {O : Type v} (C : Cat.{u} O)
set_option autoImplicit false

/-- The cone of X → 0 is an actual degree-one shift of X. The inverse
to its connecting arrow exists by the representable LES, not by a
presupplied rotation or arbitrary chosen shift structure. -/
theorem actualConesSupplyPositiveOneShift85 (cones : C.Cones) (X : O) :
    ∃ Y, Nonempty (C.Iso Y X 1) := by
  obtain ⟨Z,b₀,c₀,tri₀⟩ := cones (C.one X) (C.one_mem X)
  have hz : C.IsZero Z := tri₀.cone_zero (Iso.refl C X) rfl
  obtain ⟨U,b,c,tri⟩ := cones (0 : C.Hom X Z) (C.W X Z 0).zero_mem
  let d : C.W X X ((-1:ℤ) + 1) := ⟨C.one X, by simpa using C.one_mem X⟩
  obtain ⟨v,hv⟩ := (tri.cov₃ X (-1) d).mp (Subtype.ext (C.to_zero hz _))
  have hr : C.mul v.val c = C.one X := congrArg Subtype.val hv
  have inj : Function.Injective (C.post tri.gc U 0 (0+1) rfl) := by
    intro l r he
    have hd : (C.post tri.gc U 0 (0+1) rfl) (l-r) = 0 := by
      rw [map_sub, he, sub_self]
    obtain ⟨w,hw⟩ := (tri.cov₂ U 0 (l-r)).mp hd
    have hw0 : w = 0 := Subtype.ext (C.to_zero hz _)
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  let a : C.W U U 0 := ⟨C.mul c v.val, C.mul_mem' tri.gc v.property (by omega)⟩
  let e : C.W U U 0 := ⟨C.one U,C.one_mem U⟩
  have hpost : (C.post tri.gc U 0 (0+1) rfl) a =
      (C.post tri.gc U 0 (0+1) rfl) e := by
    apply Subtype.ext
    change C.mul (C.mul c v.val) c = C.mul (C.one U) c
    rw [C.assoc, hr, C.mul_one, C.one_mul]
  exact ⟨U,⟨⟨c,v.val,tri.gc,v.property,congrArg Subtype.val (inj hpost),hr⟩⟩⟩

/-- A single choice of a negative shift for every actual source object
suffices. No shift of an unrelated periodic probe or completed target
is used. -/
theorem actualAllRightPerfectShiftsFromConesAndDesuspension85 (cones : C.Cones)
    (neg : ∀ X : O, ∃ Y, Nonempty (C.Iso Y X (-1))) : C.Shifts := by
  intro X s
  induction s using Int.induction_on generalizing X with
  | zero => exact ⟨X,⟨Iso.refl C X⟩⟩
  | succ n ih =>
    obtain ⟨Z,⟨a⟩⟩ := ih X
    obtain ⟨Y,⟨b⟩⟩ := actualConesSupplyPositiveOneShift85 C cones Z
    exact ⟨Y,⟨b.comp a (by omega)⟩⟩
  | pred n ih =>
    obtain ⟨Z,⟨a⟩⟩ := ih X
    obtain ⟨Y,⟨b⟩⟩ := neg Z
    exact ⟨Y,⟨b.comp a (by omega)⟩⟩

#print axioms actualConesSupplyPositiveOneShift85
#print axioms actualAllRightPerfectShiftsFromConesAndDesuspension85
end HigherReconstruction.Periodic.Cat
end