import HigherReconstruction.HHBCKCategory
import HigherReconstruction.HHBarStrictDG
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-! The literal cohomology quasi-isomorphism property on native homotopy classes. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open DGSide CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} {P : DGSide M Q}
  {X Y : Obj P}

namespace Closed

def cycles (f : Closed X Y) (i : ℤ) : At.cycles X.dg.weight X.dg.δ i →ₗ[k]
    At.cycles Y.dg.weight Y.dg.δ i :=
  f.f.restrict (by
    intro x hx
    refine ⟨by simpa using f.graded.2 i x hx.1,?_⟩
    change Y.dg.δ (f.f x) = 0
    have hd : X.dg.δ x = 0 := hx.2
    rw [f.chain,hd,map_zero])

def onH (f : Closed X Y) (i : ℤ) :
    At.H X.dg.weight X.dg.δ i →ₗ[k] At.H Y.dg.weight Y.dg.δ i :=
  (At.boundaries X.dg.weight X.dg.δ i).mapQ _ (f.cycles i) (by
    rintro z ⟨y,hy,h⟩
    exact ⟨f.f y,by simpa using f.graded.2 _ y hy,(f.chain y).trans (congrArg f.f h)⟩)

theorem onH_homotopic {f g : Closed X Y} (e : Homotopic f g) (i : ℤ) :
    f.onH i = g.onH i := by
  obtain ⟨h,hh,he⟩ := e
  apply LinearMap.ext
  intro a
  obtain ⟨z,rfl⟩ := (At.boundaries X.dg.weight X.dg.δ i).mkQ_surjective a
  apply sub_eq_zero.mp
  change (At.boundaries Y.dg.weight Y.dg.δ i).mkQ (f.cycles i z) -
    (At.boundaries Y.dg.weight Y.dg.δ i).mkQ (g.cycles i z) = 0
  rw [← map_sub]
  apply (At.zero_iff _).mpr
  refine ⟨h z.val,by simpa only [sub_eq_add_neg] using hh.2 i z.val z.property.1,?_⟩
  have e' := he z.val
  have hd : X.dg.δ z.val = 0 := z.property.2
  rw [hd,map_zero,add_zero] at e'
  exact e'.symm

end Closed

def onH (f : X ⟶ Y) (i : ℤ) : At.H X.dg.weight X.dg.δ i →ₗ[k]
    At.H Y.dg.weight Y.dg.δ i :=
  Quotient.liftOn f (fun g => Closed.onH g i) (fun _ _ h => Closed.onH_homotopic h i)

def quasi (P : DGSide M Q) : MorphismProperty (Obj P) :=
  fun _ _ f => ∀ i, Function.Bijective (onH f i)

variable {S : Type u} [AddCommGroup S] [Module k S] {U : RightAct k R S}

theorem augmentation_quasi (Y : Resolution P U) (h : iSupIndep Y.dg.weight) :
    quasi P (asClass (augmentation Y h)) := by
  intro i
  change Function.Bijective ((augmentation Y h).onH i)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨z,rfl⟩ := (At.boundaries Y.dg.weight Y.dg.δ i).mkQ_surjective x
    intro e
    change (At.boundaries (concentrated P U).weight (concentrated P U).δ i).mkQ
      ((augmentation Y h).cycles i z) = 0 at e
    obtain ⟨y,_,hy⟩ := (At.zero_iff _).mp e
    have hz : Y.ε z.val = 0 := hy.symm
    obtain ⟨w,hw,ew⟩ := Y.reflect i z.val z.property.1 z.property.2 hz
    exact (At.zero_iff _).mpr ⟨w,hw,ew⟩
  · intro x
    obtain ⟨z,rfl⟩ := (At.boundaries (concentrated P U).weight (concentrated P U).δ i).mkQ_surjective x
    by_cases e : i = 0
    · subst i
      obtain ⟨w,hw,ew,eq⟩ := Y.lift z.val
      refine ⟨(At.boundaries Y.dg.weight Y.dg.δ 0).mkQ ⟨w,hw,ew⟩,?_⟩
      exact congrArg ((At.boundaries (concentrated P U).weight (concentrated P U).δ 0).mkQ)
        (Subtype.ext eq)
    · have hz : z.val = 0 := by simpa [concentrated,e] using z.property.1
      have ez : z = 0 := Subtype.ext hz
      refine ⟨0,?_⟩
      rw [ez,map_zero,map_zero]

#print axioms Closed.onH_homotopic
#print axioms augmentation_quasi
end HigherReconstruction.HHBarMap.LiteralK
end
