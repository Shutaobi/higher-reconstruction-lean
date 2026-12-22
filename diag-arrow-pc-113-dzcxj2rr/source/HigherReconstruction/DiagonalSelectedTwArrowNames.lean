import HigherReconstruction.DiagonalSelectedTwArrowClosure
import HigherReconstruction.HHBarUnmarkCOS

/-!
§3.2: direction-sensitive A∞ transport on the actual presented dg models.
The two gradings are the integer, suspended gradings; columns at n
are cochains in original degree n+1.
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open DiagonalTower
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 190000
variable {k A B L : Type} [Field k] {g : A → ℤ} {h : B → ℤ} {i : L → ℤ}
  {r : Ops k A} {s : Ops k B} {m : Ops k L}

open scoped TensorProduct

/-- Only the right homotopy half of Prouté's conclusion, Keller §3.7(b),
on the uncurved reduced bars extended by zero for H on the empty word.
The minus-one map in the right tensor slot crosses the left word:
hence the parity precomposition in Relative. -/
def Proute (k : Type) [Field k] : Prop :=
  ∀ {A B : Type} {g : A → ℤ} {h : B → ℤ} {r : Ops k A} {s : Ops k B},
    Target g r → Target h s → ∀ (u : Columns g r h s), u.IsoH →
    ∃ (v : Columns h s g r) (H : Module.End k (Words k B)),
      H 1 = 0 ∧
      (∀ (n : ℤ) (x : Words k B), x ∈ BarTriangular.Homogeneous k h n →
        H x ∈ BarTriangular.Homogeneous k h (n-1)) ∧
      Relative LinearMap.id (((expand u.f).comp (expand v.f)).comp (parity h)) H ∧
      (expand u.f).comp (expand v.f) - LinearMap.id =
        (insertionBar h s).comp H + H.comp (insertionBar h s)

theorem homotopy_letter {F G : Words k A →ₗ[k] Words k B}
    (H : Words k A →ₗ[k] Words k B) (H₀ : H 1 = 0)
    (rel : Relative F G H) (F₀ : F 1 = 1) (G₀ : G 1 = 1)
    (y : Letters k A) :
    H (letter y) = letter (corestrict (H (letter y))) := by
  have hx : deconcat (H (letter y)) =
      H (letter y) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] H (letter y) := by
    rw [rel.apply,deconcat_letter]
    simp only [map_add,TensorProduct.map_tmul,
      H₀,TensorProduct.zero_tmul,TensorProduct.tmul_zero,zero_add,add_zero,F₀,G₀]
  apply sub_eq_zero.mp
  apply primitive_detected
  · rw [map_sub,hx,deconcat_letter,TensorProduct.sub_tmul,TensorProduct.tmul_sub]
    abel
  · rw [map_sub,← LinearMap.comp_apply corestrict letter,Model.corestrict_letter_id,
      LinearMap.id_apply,sub_self]

/-- In particular the inverse is a section on the homogeneous cohomology
of the target. The witness is the one-letter projection of that very H. -/
theorem Proute.reversal (p : Proute k) : Reversal k := by
  intro A B g h r s a b u iso
  obtain ⟨v,H,H₀,grade,rel,diff⟩ := p a b u iso
  refine ⟨v,?_⟩
  intro n y hy dy
  let z := corestrict (H (letter y))
  have hz : z ∈ Fiber k h (n-1) :=
    fiber_iff.mpr (Characteristic.DiagonalBar.from_word
      (grade n _ (letter_grade (fiber_iff.mp hy))))
  refine ⟨z,hz,?_⟩
  have ev : expand v.f (letter y) = letter (unary v.f y) :=
    LinearMap.congr_fun (Model.expand_letter v.f) _
  have eu : expand u.f (letter (unary v.f y)) = letter (unary u.f (unary v.f y)) :=
    LinearMap.congr_fun (Model.expand_letter u.f) _
  have d (x : Letters k B) : insertionBar h s (letter x) = letter (unary s x) :=
    LinearMap.congr_fun (Columns.insert_primitive h s) x
  have hz' : H (letter y) = letter z := by
    refine homotopy_letter H H₀ rel rfl ?_ y
    rw [LinearMap.comp_apply,parity_one,LinearMap.comp_apply]
    exact (congrArg (expand u.f) (expand_empty v.f)).trans (expand_empty u.f)
  have w := LinearMap.congr_fun diff (letter y)
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.id_apply,ev,eu,hz',d,dy,map_zero,add_zero] at w
  have e (x : Letters k B) : corestrict (letter x) = x :=
    LinearMap.congr_fun Model.corestrict_letter_id x
  have c := congrArg corestrict w
  rw [map_sub,e,e,e] at c
  exact (sub_eq_iff_eq_add.mp c).trans (add_comm _ _)
#print axioms homotopy_letter
#print axioms Proute.reversal
end HigherReconstruction.ContactDescent.Small.Bridge
end

/-!
§3.2: direction-sensitive A∞ transport on the actual presented dg models.
The two gradings are the integer, suspended gradings; columns at n
are cochains in original degree n+1.
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open DiagonalTower
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 190000
variable {k A B L : Type} [Field k] {g : A → ℤ} {h : B → ℤ} {i : L → ℤ}
  {r : Ops k A} {s : Ops k B} {m : Ops k L}

open Characteristic.K.HExt.Unary.Monomial

/-- The one-object minimal instance of COS 4.1 in the prenatural
homotopy convention of Definitions 1.12 and 1.18. Write H with the
sign for F'−F and our positive suspended differential. The extension
of H has zero value on the empty word. No equality of unary parts
is assumed. -/
def StrictPath (k : Type) [Field k] : Prop :=
  ∀ {A B : Type} {g : A → ℤ} {h : B → ℤ} {r : Ops k A} {s : Ops k B}
    {i : A} {j : B}, Graph.UnitModel g i r → Graph.UnitModel h j s →
    Graph.SplitUnit k g i → ∀ (f : Columns g r h s), f.f [i] = Finsupp.single j 1 →
    ∃ (v : Columns g r h s) (H : Words k A →ₗ[k] Words k B),
      HHBarMap.Strict i j v.f ∧ H 1 = 0 ∧
      (∀ (n : ℤ) (x : Words k A), x ∈ BarTriangular.Homogeneous k g n →
        H x ∈ BarTriangular.Homogeneous k h (n-1)) ∧
      Relative (expand f.f) ((expand v.f).comp (parity g)) H ∧
      taylor v.f - taylor f.f =
        corestrict.comp ((insertionBar h s).comp H + H.comp (insertionBar g r))

private theorem on_minimal_letters (g : A → ℤ) (r : Ops k A)
    (hr : ∀ a, r [a] = 0) (y : Letters k A) :
    insertionBar g r (letter y) = 0 := by
  have z : unary r = 0 := by
    apply HHBarMap.ext_letter
    intro a
    rw [unary_single,hr,LinearMap.zero_apply]
  rw [← LinearMap.comp_apply,Columns.insert_primitive,LinearMap.comp_apply,z,
    LinearMap.zero_apply,map_zero]

theorem StrictPath.unary_eq (q : StrictPath k) : Graph.COS41.{0,0} k := by
  intro A B g h r s i j a b unit f f₀ fg fc f₁
  let F : Columns g r h s := ⟨f,f₀,fg,fc⟩
  obtain ⟨v,H,st,H₀,_,rel,bound⟩ := q a b unit F f₁
  refine ⟨v.f,v.empty,v.grade,v.chain,st,?_⟩
  intro x
  let y : Letters k A := Finsupp.single x 1
  have u : H (letter y) = letter (corestrict (H (letter y))) := by
    refine homotopy_letter H H₀ rel (expand_empty F.f) ?_ y
    rw [LinearMap.comp_apply,parity_one]
    exact expand_empty v.f
  have dh : insertionBar h s (H (letter y)) = 0 :=
    (congrArg (insertionBar h s) u).trans (on_minimal_letters h s b.minimal _)
  have w := LinearMap.congr_fun bound (letter y)
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,
    dh,on_minimal_letters g r a.minimal,map_zero,zero_add] at w
  have e := sub_eq_zero.mp w
  rw [show letter y = word [x] by simp [y],taylor_word,taylor_word] at e
  exact e

#print axioms StrictPath.unary_eq
end HigherReconstruction.ContactDescent.Small.Bridge
end
