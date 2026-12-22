import HigherReconstruction.HHSharpSplit

/-! # The first-letter decomposition gives the actual cone resolution. -/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

namespace TensorWords
variable (k I) (g : I → ℤ) (neg : ∀ i, g i ≤ -1)

def cells : Cells (graded k I g neg).side I where
  zero := (graded k I g neg).zero
  residue := AlgHom.id k k
  deg := g
  a i := word [i]
  hom i := by
    rw [Grading.weight_eq]
    exact (show word (k:=k) [i] ∈ Homogeneous k g (g i) from by
      simpa [degree] using word_grade (k:=k) g [i])
  aug i := aug_cons k I i []

theorem some_single (i : I) (x : Words k I) :
    (cells k I g neg).attach (Finsupp.single (some i) x) =
      join k I (Finsupp.single i x) := by
  rw [Cells.attach_single,join_single]
  rfl

theorem split_attach (x : Option I →₀ Words k I) (i : I) :
    split k I ((cells k I g neg).attach x) i = x (some i) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h j => rw [map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,h,j]
  | single l v =>
    cases l with
    | none => rw [Cells.attach_none,map_zero,Finsupp.zero_apply,Finsupp.single_eq_of_ne (by simp)]
    | some j =>
      rw [some_single,split_join]
      by_cases e : i=j
      · subst j
        rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne (by simpa using e)]

def includeLetters : (I →₀ Words k I) →ₗ[k] Option I →₀ Words k I :=
  Finsupp.lsum k fun i => Finsupp.lsingle (some i)

theorem attach_include : (cells k I g neg).attach.comp (includeLetters k I) = join k I := by
  apply Finsupp.lhom_ext
  intro i q
  rw [LinearMap.comp_apply,includeLetters,Finsupp.lsum_single,Finsupp.lsingle_apply,some_single]

theorem resolution_exact : (cells k I g neg).Exact := by
  constructor
  · intro x e i
    rw [← split_attach k I g neg x i,e,map_zero,Finsupp.zero_apply]
  · intro q e
    have h := join_split k I q
    change aug k I q = 0 at e
    rw [e,zero_smul,add_zero,← attach_include k I g neg] at h
    exact ⟨_,h⟩

abbrev Ext (p : ℤ) := (cells k I g neg).Ext p

def ext (p : ℤ) : Ext k I g neg p ≃ₗ[k] ((cells k I g neg).Index p → k) :=
  (cells k I g neg).extEquiv (resolution_exact k I g neg) p

theorem rank_zero : Module.finrank k (Ext k I g neg 0) = 1 := by
  apply (cells k I g neg).rank_one (resolution_exact k I g neg) 0 none (by simp [Cells.w])
  rintro (_|i) h
  · rfl
  · change g i - 1 = -0 at h
    have := neg i
    omega

theorem vanish_above (d : ℤ) (hd : 0 ≤ d) (bound : ∀ i, 1-d ≤ g i)
    (p : ℤ) (hp : d < p) : Subsingleton (Ext k I g neg p) :=
  (cells k I g neg).vanish_above (resolution_exact k I g neg) d hd bound p hp

end TensorWords

end HigherReconstruction.HHSharp
