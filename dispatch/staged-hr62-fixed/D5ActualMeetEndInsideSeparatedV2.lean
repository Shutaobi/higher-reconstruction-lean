import D5ActualOriginalCechMeetEndFaceRead

/-! A genuine end of C_W(T) is determined by all its reads on opens
inside W. The restriction from V to V ∩ W of this same coefficient
is the inside equivalence on the original T sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetRestrictToMeet_apply (W V : X.Opens) (T : X.Modules)
    (x : chartSections V (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualSectionsRestriction V (V ⊓ W) inf_le_left (nativeActualMeetCoefficientSheaf W T) x =
      nativeActualMeetSectionsIncl W (V ⊓ W) T x := by
  let Z := V ⊓ W
  let h : Z ≤ V := inf_le_left
  let F := T.val.presheaf
  let a : op Z ⟶ op (Z ⊓ W) :=
    (nativeActualMeetOpenFunctor W).op.map (homOfLE h).op
  let b : op Z ⟶ op (Z ⊓ W) := (homOfLE (inf_le_left : Z ⊓ W ≤ Z)).op
  change F.map a x = F.map b x
  exact congrArg (fun k : op Z ⟶ op (Z ⊓ W) => F.map k x) (Subsingleton.elim _ _)

theorem nativeActualMeetRestrictToMeet_injective (W V : X.Opens) (T : X.Modules) :
    Function.Injective (fun x : chartSections V (nativeActualMeetCoefficientSheaf W T) =>
      nativeActualSectionsRestriction V (V ⊓ W) inf_le_left (nativeActualMeetCoefficientSheaf W T) x) := by
  intro x y h
  apply (nativeActualMeetSectionsInsideEquiv W (V ⊓ W) inf_le_right T).injective
  simpa only [nativeActualMeetSectionsInsideEquiv_apply, nativeActualMeetRestrictToMeet_apply] using h

theorem nativeActualMeetEnd_eval_eq_of_insideRead (W V : X.Opens) (h : V ≤ W)
    (T : X.Modules)
    {f g : nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W T}
    (read : nativeActualMeetInsideEndRead W V h T f = nativeActualMeetInsideEndRead W V h T g) :
    evalLinear V (nativeActualMeetCoefficientSheaf W T) f =
      evalLinear V (nativeActualMeetCoefficientSheaf W T) g := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := (nativeActualMeetSectionsInsideEquiv W V h T).surjective y
  have hy : nativeActualMeetSectionsIncl W V T x = y :=
    (nativeActualMeetSectionsInsideEquiv_apply W V h T x).symm.trans hx
  rw [← hy]
  exact (nativeActualMeetInsideEndRead_eval W V h T f x).symm.trans
    ((congrArg (fun z : chartSections V T => nativeActualMeetSectionsIncl W V T z)
      (LinearMap.congr_fun read x)).trans (nativeActualMeetInsideEndRead_eval W V h T g x))

theorem nativeActualMeetEnd_eq_of_insideReads (W : X.Opens) (T : X.Modules)
    {f g : nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W T}
    (read : ∀ (V : X.Opens) (h : V ≤ W),
      nativeActualMeetInsideEndRead W V h T f = nativeActualMeetInsideEndRead W V h T g) :
    f = g := by
  ext V : 2
  apply ConcreteCategory.hom_ext
  intro x
  let C := nativeActualMeetCoefficientSheaf W T
  let U := V.unop
  let Z := U ⊓ W
  let h : Z ≤ U := inf_le_left
  let r := nativeActualSectionsRestriction U Z h C
  change evalLinear U C f x = evalLinear U C g x
  apply nativeActualMeetRestrictToMeet_injective W U T
  change r (evalLinear U C f x) = r (evalLinear U C g x)
  calc
    _ = evalLinear Z C f (r x) := (evalLinear_restrict U Z h C f x).symm
    _ = evalLinear Z C g (r x) :=
      LinearMap.congr_fun (nativeActualMeetEnd_eval_eq_of_insideRead W Z inf_le_right T (read Z inf_le_right)) (r x)
    _ = _ := evalLinear_restrict U Z h C g x

#print axioms nativeActualMeetRestrictToMeet_injective
#print axioms nativeActualMeetEnd_eval_eq_of_insideRead
#print axioms nativeActualMeetEnd_eq_of_insideReads
end HigherReconstruction.D5ActualAffine
end
