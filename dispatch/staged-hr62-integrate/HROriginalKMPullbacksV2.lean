import Mathlib.AlgebraicGeometry.Gluing

/-!
# Base change of the original scheme comparison

There are two distinct targets. A chosen arc B → H is over the simultaneous-
resolution parameter scheme H. The completion morphism R → C lies instead
over the affine contraction target C of the family over that arc. The result
is about the two specified scheme pullbacks; identifying R with Spec of the
actual completed local ring is separate. Neither flatness of either arrow
nor commutation of schematic closure with base change is used.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.HROriginalKMPullbacks

universe u

noncomputable section

variable {A B U S T : Scheme.{u}}

def changeMap (a : A ⟶ S) (b : B ⟶ S) (e : T ⟶ S)
    [HasPullback a e] [HasPullback b e] (f : A ⟶ B)
    (hf : f ≫ b = a) : pullback a e ⟶ pullback b e :=
  pullback.lift (pullback.fst a e ≫ f) (pullback.snd a e) (by
    rw [Category.assoc, hf, pullback.condition])

@[simp, reassoc (attr := simp)]
theorem changeMap_fst (a : A ⟶ S) (b : B ⟶ S) (e : T ⟶ S)
    [HasPullback a e] [HasPullback b e] (f : A ⟶ B)
    (hf : f ≫ b = a) :
    changeMap a b e f hf ≫ pullback.fst b e = pullback.fst a e ≫ f := by
  simp [changeMap]

@[simp, reassoc (attr := simp)]
theorem changeMap_snd (a : A ⟶ S) (b : B ⟶ S) (e : T ⟶ S)
    [HasPullback a e] [HasPullback b e] (f : A ⟶ B)
    (hf : f ≫ b = a) :
    changeMap a b e f hf ≫ pullback.snd b e = pullback.snd a e := by
  simp [changeMap]

theorem inverse_over (a : A ⟶ S) (b : B ⟶ S) (I : A ≅ B)
    (hI : I.hom ≫ b = a) : I.inv ≫ a = b := by
  rw [← hI, I.inv_hom_id_assoc]

def changeIso (a : A ⟶ S) (b : B ⟶ S) (e : T ⟶ S)
    [HasPullback a e] [HasPullback b e] (I : A ≅ B)
    (hI : I.hom ≫ b = a) : pullback a e ≅ pullback b e where
  hom := changeMap a b e I.hom hI
  inv := changeMap b a e I.inv (inverse_over a b I hI)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]

theorem changeIso_on_same_chart (a : A ⟶ S) (b : B ⟶ S) (e : T ⟶ S)
    [HasPullback a e] [HasPullback b e]
    (I : A ≅ B) (hI : I.hom ≫ b = a) (c : U ⟶ S) [HasPullback c e]
    (jA : U ⟶ A) (jB : U ⟶ B) (hA : jA ≫ a = c) (hB : jB ≫ b = c)
    (hChart : jA ≫ I.hom = jB) :
    changeMap c a e jA hA ≫ (changeIso a b e I hI).hom =
      changeMap c b e jB hB := by
  apply pullback.hom_ext
  · simp [changeIso, Category.assoc, hChart]
  · simp [changeIso, Category.assoc]

def chart (b : B ⟶ S) (e : T ⟶ S) (j : U ⟶ B)
    [HasPullback b e] [HasPullback (j ≫ b) e] :
    pullback (j ≫ b) e ⟶ pullback b e :=
  changeMap (j ≫ b) b e j rfl

@[simp, reassoc (attr := simp)]
theorem chart_fst (b : B ⟶ S) (e : T ⟶ S) (j : U ⟶ B)
    [HasPullback b e] [HasPullback (j ≫ b) e] :
    chart b e j ≫ pullback.fst b e = pullback.fst (j ≫ b) e ≫ j :=
  changeMap_fst (j ≫ b) b e j rfl

@[simp, reassoc (attr := simp)]
theorem chart_snd (b : B ⟶ S) (e : T ⟶ S) (j : U ⟶ B)
    [HasPullback b e] [HasPullback (j ≫ b) e] :
    chart b e j ≫ pullback.snd b e = pullback.snd (j ≫ b) e :=
  changeMap_snd (j ≫ b) b e j rfl

section Original

variable {KM H E C R V : Scheme.{u}}
variable (p : KM ⟶ H) (arc : E ⟶ H) [HasPullback p arc]
variable (s : pullback p arc ⟶ C) (comp : R ⟶ C) [HasPullback s comp]
variable (j : V ⟶ KM) [HasPullback (j ≫ p) arc]
variable [HasPullback (chart p arc j ≫ s) comp]

/-- The image in the actual original universal scheme, after the two distinct
base changes along the arc and the completion of the contraction target. -/
theorem completedChart_to_original :
    chart s comp (chart p arc j) ≫ pullback.fst s comp ≫ pullback.fst p arc =
      pullback.fst (chart p arc j ≫ s) comp ≫ pullback.fst (j ≫ p) arc ≫ j := by
  simp [Category.assoc]

theorem completedChart_to_contraction_completion :
    chart s comp (chart p arc j) ≫ pullback.snd s comp =
      pullback.snd (chart p arc j ≫ s) comp :=
  chart_snd s comp (chart p arc j)

end Original

section Comparison

variable {G KM H E C R : Scheme.{u}}
variable (g : G ⟶ H) (p : KM ⟶ H) (arc : E ⟶ H)
variable [HasPullback g arc] [HasPullback p arc]
variable (I : G ≅ KM) (hI : I.hom ≫ p = g)
variable (s : pullback p arc ⟶ C) (comp : R ⟶ C) [HasPullback s comp]

abbrev afterArc : pullback g arc ≅ pullback p arc := changeIso g p arc I hI

variable [HasPullback ((afterArc g p arc I hI).hom ≫ s) comp]

def afterContractionCompletion :
    pullback ((afterArc g p arc I hI).hom ≫ s) comp ≅ pullback s comp :=
  changeIso _ s comp (afterArc g p arc I hI) rfl

theorem afterContractionCompletion_to_original :
    (afterContractionCompletion g p arc I hI s comp).hom ≫ pullback.fst s comp ≫
      pullback.fst p arc =
    pullback.fst ((afterArc g p arc I hI).hom ≫ s) comp ≫ pullback.fst g arc ≫ I.hom := by
  simp [afterContractionCompletion, afterArc, changeIso, Category.assoc]

theorem afterContractionCompletion_to_base :
    (afterContractionCompletion g p arc I hI s comp).hom ≫ pullback.snd s comp =
    pullback.snd ((afterArc g p arc I hI).hom ≫ s) comp := by
  simp [afterContractionCompletion, changeIso]

end Comparison

end

end AlgebraicGeometry.Scheme.HROriginalKMPullbacks

#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.changeMap_fst
#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.changeMap_snd
#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.changeIso
#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.changeIso_on_same_chart
#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.completedChart_to_original
#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.completedChart_to_contraction_completion
#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.afterContractionCompletion_to_original
#print axioms AlgebraicGeometry.Scheme.HROriginalKMPullbacks.afterContractionCompletion_to_base
