import HigherReconstruction.HHBCKClosed

/-! The homotopy-category skeleton here uses actual module objects (not
objects of a supplied category) and the literal null-homotopy relation. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} {P : DGSide M Q}

instance (P : DGSide M Q) : CategoryStruct (Obj P) where
  Hom X Y := Quotient (Closed.homotopySetoid X Y)
  id X := Quotient.mk _ (Closed.ident X)
  comp := Quotient.map₂ Closed.comp (fun _ _ f _ _ g =>
    Closed.hom_trans (Closed.hom_post f _) (Closed.hom_pre g _))

instance (P : DGSide M Q) : Category (Obj P) where
  toCategoryStruct := inferInstance
  id_comp := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | _ f => exact congrArg (Quotient.mk _) (Closed.ext (LinearMap.comp_id f.f))
  comp_id := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | _ f => exact congrArg (Quotient.mk _) (Closed.ext (LinearMap.id_comp f.f))
  assoc := by
    intro V W X Y f g h
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        induction h using Quotient.inductionOn with
        | _ h => exact congrArg (Quotient.mk _) (Closed.ext (LinearMap.comp_assoc _ _ _).symm)

def asClass {X Y : Obj P} (f : Closed X Y) : X ⟶ Y := Quotient.mk _ f

theorem class_eq_iff {X Y : Obj P} (f g : Closed X Y) :
    asClass f = asClass g ↔ Closed.Homotopic f g :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (Closed.homotopySetoid X Y) f g h⟩

variable {S : Type u} [AddCommGroup S] [Module k S] {U : RightAct k R S}

def resolutionObj (Y : Resolution P U) (h : iSupIndep Y.dg.weight) : Obj P where
  V := Y.X
  dg := Y.dg
  spans := Y.spans
  independent := h

theorem one_grade_indep {V : Type u} [AddCommGroup V] [Module k V] (j : ℤ) :
    iSupIndep (fun i : ℤ => if i=j then (⊤ : Submodule k V) else ⊥) := by
  intro i
  by_cases hi : i=j
  · subst i
    have h : (⨆ (b : ℤ) (_ : b ≠ j), if b=j then (⊤ : Submodule k V) else ⊥) ≤ ⊥ := by
      refine iSup_le fun b => iSup_le fun hb => ?_
      simp [hb]
    exact disjoint_bot_right.mono_right h
  · simp [hi]

def concentratedObj (P : DGSide M Q) (U : RightAct k R S) : Obj P where
  V := S
  dg := concentrated P U
  spans := by
    apply top_unique
    have e : (concentrated P U).weight 0 = ⊤ := by simp [concentrated]
    exact e ▸ le_iSup (concentrated P U).weight 0
  independent := one_grade_indep 0

def augmentation (Y : Resolution P U) (h : iSupIndep Y.dg.weight) :
    Closed (resolutionObj Y h) (concentratedObj P U) where
  f := Y.ε
  graded := Y.homogeneous
  chain x := (Y.chain x).symm

#print axioms class_eq_iff
#print axioms augmentation
end HigherReconstruction.HHBarMap.LiteralK
end
