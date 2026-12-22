import Mathlib.CategoryTheory.Functor.Basic

/-!
An ordinary right-roof criterion. It does not posit any source roof
normal form in the key Ore step: the two explicit inputs are a roof for
each target arrow and detection of equality of *raw* source arrows.
The next file may use the resulting Ore squares in localization zigzags.
-/
noncomputable section
namespace HigherReconstruction.DiagonalTower.NativeRightRoof
open CategoryTheory
universe u v w u₁ v₁ w₁
variable {C : Type u} {L : Type v} {W : Type w}
variable [Category.{u₁} C] [Category.{v₁} L] [Category.{w₁} W]
variable (Q : C ⥤ L) (E : L ⥤ W)

def ActualRightRoof31 {A B : C} (f : Q.obj A ⟶ Q.obj B) : Prop :=
  ∃ (Z : C) (s : B ⟶ Z) (a : A ⟶ Z), IsIso (Q.map s) ∧ f ≫ Q.map s = Q.map a

def TargetRightRoofCover31 : Prop :=
  ∀ {A B : C} (f : E.obj (Q.obj A) ⟶ E.obj (Q.obj B)),
    ∃ (Z : C) (s : B ⟶ Z) (a : A ⟶ Z), IsIso (Q.map s) ∧
      f ≫ E.map (Q.map s) = E.map (Q.map a)

def TargetRawEqualityDetect31 : Prop :=
  ∀ {A B : C} (a b : A ⟶ B), E.map (Q.map a) = E.map (Q.map b) → Q.map a = Q.map b

theorem actualRightRoof_raw31 {A B : C} (f : A ⟶ B) : ActualRightRoof31 Q (Q.map f) := by
  refine ⟨B,𝟙 B,f,?_,?_⟩
  · rw [CategoryTheory.Functor.map_id Q]
    infer_instance
  · rw [CategoryTheory.Functor.map_id Q,Category.comp_id]

theorem actualRightRoof_rawInv31 {A B : C} (s : A ⟶ B) (hs : IsIso (Q.map s)) :
    letI : IsIso (Q.map s) := hs
    ActualRightRoof31 Q (inv (Q.map s)) := by
  letI : IsIso (Q.map s) := hs
  refine ⟨B,s,𝟙 B,hs,?_⟩
  rw [IsIso.inv_hom_id,CategoryTheory.Functor.map_id Q]

theorem actualRightRoof_ore31 (cover : TargetRightRoofCover31 Q E)
    (detect : TargetRawEqualityDetect31 Q E) {A B C₀ : C}
    (s : A ⟶ B) (f : A ⟶ C₀) (hs : IsIso (Q.map s)) :
    ∃ (Z : C) (a : C₀ ⟶ Z) (b : B ⟶ Z),
      IsIso (Q.map a) ∧ Q.map (f ≫ a) = Q.map (s ≫ b) := by
  let J := Q ⋙ E
  letI : IsIso (Q.map s) := hs
  letI : IsIso (J.map s) := by
    change IsIso (E.map (Q.map s))
    infer_instance
  let v := inv (J.map s) ≫ J.map f
  obtain ⟨Z,a,b,ha,hb⟩ := cover v
  have hS : J.map s ≫ v = J.map f := by
    change J.map s ≫ (inv (J.map s) ≫ J.map f) = J.map f
    rw [← Category.assoc,IsIso.hom_inv_id,Category.id_comp]
  have hJ : J.map (f ≫ a) = J.map (s ≫ b) := by
    calc
      _ = J.map f ≫ J.map a := J.map_comp f a
      _ = (J.map s ≫ v) ≫ J.map a := congrArg (fun z => z ≫ J.map a) hS.symm
      _ = J.map s ≫ J.map b := by
        change v ≫ J.map a = J.map b at hb
        rw [Category.assoc,hb]
      _ = _ := (J.map_comp s b).symm
  exact ⟨Z,a,b,ha,detect (f ≫ a) (s ≫ b) hJ⟩

theorem actualRightRoof_comp31 (cover : TargetRightRoofCover31 Q E)
    (detect : TargetRawEqualityDetect31 Q E) {A B C₀ : C}
    {u : Q.obj A ⟶ Q.obj B} {v : Q.obj B ⟶ Q.obj C₀}
    (hu : ActualRightRoof31 Q u) (hv : ActualRightRoof31 Q v) : ActualRightRoof31 Q (u ≫ v) := by
  obtain ⟨X,s,f,hs,hf⟩ := hu
  obtain ⟨Y,t,g,ht,hg⟩ := hv
  obtain ⟨Z,a,b,ha,hab⟩ := actualRightRoof_ore31 Q E cover detect s g hs
  letI : IsIso (Q.map t) := ht
  letI : IsIso (Q.map a) := ha
  refine ⟨Z,t ≫ a,f ≫ b,?_,?_⟩
  · rw [CategoryTheory.Functor.map_comp Q]
    infer_instance
  · calc
      _ = u ≫ ((v ≫ Q.map t) ≫ Q.map a) := by
        rw [CategoryTheory.Functor.map_comp Q]
        simp only [Category.assoc]
      _ = u ≫ Q.map (g ≫ a) := by rw [hg,CategoryTheory.Functor.map_comp Q]
      _ = (u ≫ Q.map s) ≫ Q.map b := by rw [hab,CategoryTheory.Functor.map_comp Q,Category.assoc]
      _ = _ := by rw [hf,CategoryTheory.Functor.map_comp Q]

theorem actualRightRoof_target_full31 (cover : TargetRightRoofCover31 Q E)
    {A B : C} (u : E.obj (Q.obj A) ⟶ E.obj (Q.obj B)) :
    ∃ v : Q.obj A ⟶ Q.obj B, E.map v = u := by
  obtain ⟨Z,s,f,hs,hf⟩ := cover u
  letI : IsIso (Q.map s) := hs
  refine ⟨Q.map f ≫ inv (Q.map s),?_⟩
  apply (cancel_mono (E.map (Q.map s))).mp
  calc
    _ = E.map ((Q.map f ≫ inv (Q.map s)) ≫ Q.map s) := (E.map_comp _ _).symm
    _ = E.map (Q.map f) := by rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    _ = _ := hf.symm

theorem actualRightRoof_target_detect31 (cover : TargetRightRoofCover31 Q E)
    (detect : TargetRawEqualityDetect31 Q E) {A B : C} {u v : Q.obj A ⟶ Q.obj B}
    (hu : ActualRightRoof31 Q u) (hv : ActualRightRoof31 Q v) (h : E.map u = E.map v) : u=v := by
  obtain ⟨X,s,f,hs,hf⟩ := hu
  obtain ⟨Y,t,g,ht,hg⟩ := hv
  obtain ⟨Z,a,b,ha,hab⟩ := actualRightRoof_ore31 Q E cover detect s t hs
  letI : IsIso (Q.map t) := ht
  letI : IsIso (Q.map a) := ha
  letI : IsIso (Q.map (t ≫ a)) := by
    rw [CategoryTheory.Functor.map_comp Q]
    infer_instance
  have h₁ : u ≫ Q.map (t ≫ a) = Q.map (f ≫ b) := by
    calc
      _ = (u ≫ Q.map s) ≫ Q.map b := by
        rw [hab,CategoryTheory.Functor.map_comp Q,Category.assoc]
      _ = _ := by rw [hf,CategoryTheory.Functor.map_comp Q]
  have h₂ : v ≫ Q.map (t ≫ a) = Q.map (g ≫ a) := by
    calc
      _ = (v ≫ Q.map t) ≫ Q.map a := by rw [CategoryTheory.Functor.map_comp Q,Category.assoc]
      _ = _ := by rw [hg,CategoryTheory.Functor.map_comp Q]
  have h₃ : E.map (Q.map (f ≫ b)) = E.map (Q.map (g ≫ a)) := by
    rw [← h₁,← h₂,CategoryTheory.Functor.map_comp E,CategoryTheory.Functor.map_comp E,h]
  exact (cancel_mono (Q.map (t ≫ a))).mp (h₁.trans ((detect _ _ h₃).trans h₂.symm))

#print axioms actualRightRoof_ore31
#print axioms actualRightRoof_comp31
#print axioms actualRightRoof_target_full31
#print axioms actualRightRoof_target_detect31
end HigherReconstruction.DiagonalTower.NativeRightRoof
end
