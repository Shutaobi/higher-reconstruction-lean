import HigherReconstruction.HHBCKLocalize
import HigherReconstruction.HHBCArrow

/-! The actual derived restriction functor. The graded complexes themselves
do not change when the action is pulled back along the algebra map. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
open CategoryTheory HHBarMap HHBarMap.LiteralK
universe u
variable {k Λ A Q R B I : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  (j : Arrow D P)

def pullObj (V : Obj P) : Obj D where
  V := V.V
  dg := j.pull V.dg
  spans := V.spans
  independent := V.independent

variable {V W : Obj P}

def pullClosed (f : Closed V W) : Closed (j.pullObj V) (j.pullObj W) where
  f := f.f
  graded := j.pull_map f.graded
  chain := f.chain

theorem pull_homotopic {f g : Closed V W} (h : Closed.Homotopic f g) :
    Closed.Homotopic (j.pullClosed f) (j.pullClosed g) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,j.pull_map ha,e⟩

def restrictK : Obj P ⥤ Obj D where
  obj := j.pullObj
  map := Quotient.map (fun f => j.pullClosed f) (fun _ _ e => j.pull_homotopic e)
  map_id _ := rfl
  map_comp f g := by
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g => rfl

theorem restrictK_quasi (f : V ⟶ W) (q : quasi P f) :
    quasi D (j.restrictK.map f) := by
  induction f using Quotient.inductionOn with
  | _ f => exact q

theorem restrictK_inverts : (quasi P).IsInvertedBy (j.restrictK ⋙ L D) :=
  fun _ _ f q => MorphismProperty.Q_inverts (quasi D) _ (j.restrictK_quasi f q)

def restrictD : LiteralK.D P ⥤ LiteralK.D D :=
  Localization.Construction.lift _ j.restrictK_inverts

theorem restrictD_fac : L P ⋙ j.restrictD = j.restrictK ⋙ L D :=
  Localization.Construction.fac _ j.restrictK_inverts

theorem restrictD_obj (V : Obj P) :
    j.restrictD.obj ((L P).obj V) = (L D).obj (j.pullObj V) := rfl

theorem restrictD_map (f : V ⟶ W) :
    j.restrictD.map ((L P).map f) = (L D).map (j.restrictK.map f) := by
  simpa only [Functor.comp_map,eqToHom_refl,Category.id_comp,Category.comp_id] using
    Functor.congr_hom j.restrictD_fac f

#print axioms pull_homotopic
#print axioms restrictK_quasi
#print axioms restrictD
#print axioms restrictD_fac
#print axioms restrictD_map
end HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
end
