import HigherReconstruction.HHSharpDVR
import HigherReconstruction.HHDGLeftModule

/-! # The failure occurs on the actual left H⁰-module used in the theorem.

An isomorphism of k-vector spaces would not suffice. We realize the
degree-(1−d) classes as an O-linear copy of K for the action descended
from multiplication, and rule out the exact finite-generation premise.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

open HigherReconstruction.HHSemi

theorem plain_presents : Presents (plain k).side where
  surj b := ⟨⟨b,by rw [Grading.weight_eq];show b ∈ plainW k 0;rw [plain_zero];trivial⟩,rfl⟩
  ker x e := ⟨0,Submodule.zero_mem _,(map_zero _).trans e.symm⟩

theorem plain_vanish (i : ℤ) (ne : i ≠ 0) : Subsingleton ((plain_presents k).Graded i) := by
  have z (x : cycles (plain k).side i) : x = 0 := by
    have h : x.val ∈ (plain k).side.weight i := x.property.1
    rw [Grading.weight_eq] at h
    change x.val ∈ plainW k i at h
    rw [plain_other k i ne,Submodule.mem_bot] at h
    exact Subtype.ext h
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := cls_surjective (plain k).side i x
  obtain ⟨v,rfl⟩ := cls_surjective (plain k).side i y
  rw [z u,z v]

variable (d : ℤ) (hd : 2 ≤ d)

def liftBase (b : O k) : (graded k d hd).side.weight 0 :=
  ⟨base k b,by rw [Grading.weight_eq];exact base_mem k d _⟩

theorem presents : Presents (graded k d hd).side where
  surj b := ⟨liftBase k d hd b,π_base k b⟩
  ker x e := by
    have h : x.val ∈ (graded k d hd).W 0 := by rw [← Grading.weight_eq];exact x.property
    exact ⟨0,Submodule.zero_mem _,(map_zero _).trans ((zeroPart k d hd).2 x.val h e).symm⟩

variable (n : ℕ)

def cycle (x : K k) : cycles (graded k d hd).side (wt d n) :=
  ⟨mono k n x,by
    constructor
    · rw [Grading.weight_eq];exact mono_mem k d hd _ _
    · exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (graded k d hd).zero _)⟩

def classOf : K k →ₗ[O k] (presents k d hd).Graded (wt d n) where
  toFun x := cls (graded k d hd).side (wt d n) (cycle k d hd n x)
  map_add' x y := by
    rw [← map_add]
    apply congrArg (cls (graded k d hd).side (wt d n))
    exact Subtype.ext (map_add (mono k n) x y)
  map_smul' b x := by
    let a := liftBase k d hd b
    have e : (graded k d hd).side.π a.val = b := π_base k b
    have h := (presents k d hd).action (wt d n) a (cycle k d hd n x)
    rw [e] at h
    refine Eq.trans ?_ h.symm
    apply congrArg (cls (graded k d hd).side (wt d n))
    exact Subtype.ext (base_mono k b n x).symm

theorem class_bijective : Function.Bijective (classOf k d hd n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,_,e⟩ := (cls_zero _ (cycle k d hd n x)).mp hx
    exact mono_injective k n ((e.symm.trans (LinearMap.congr_fun (graded k d hd).zero u)).trans
      (map_zero _).symm)
  · intro x
    obtain ⟨y,rfl⟩ := cls_surjective (graded k d hd).side (wt d n) x
    have hy : y.val ∈ (graded k d hd).side.weight (wt d n) := y.property.1
    rw [Grading.weight_eq] at hy
    change y.val ∈ W k d (wt d n) at hy
    rw [W_wt k d hd] at hy
    obtain ⟨x,hx⟩ := hy
    refine ⟨x,?_⟩
    change cls (graded k d hd).side (wt d n) (cycle k d hd n x) = _
    apply congrArg (cls (graded k d hd).side (wt d n))
    exact Subtype.ext hx

def cohomEquiv : K k ≃ₗ[O k] (presents k d hd).Graded (wt d n) :=
  LinearEquiv.ofBijective _ (class_bijective k d hd n)

def firstEquiv : K k ≃ₗ[O k] (presents k d hd).Graded (1-d) := by
  rw [← wt_zero d]
  exact cohomEquiv k d hd 0

theorem first_not_finite : ¬ Module.Finite (O k) ((presents k d hd).Graded (1-d)) :=
  fun _ => not_finite k (Module.Finite.equiv (firstEquiv k d hd).symm)

theorem fails_finiteness : ¬ (∀ i : ℤ, i < 0 → Module.Finite (O k) ((presents k d hd).Graded i)) :=
  fun h => first_not_finite k d hd (h _ (by omega))

end HigherReconstruction.HHSharp.Laurent
