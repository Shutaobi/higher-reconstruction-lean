import HigherReconstruction.DiagonalBRTVCWOmegaStripRelativeTop31
import HigherReconstruction.DiagonalBRTVCWOmegaStalkAritySupport31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryOfArityZero31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryIngress31

/-! The literal ordinary ingress is a quasi-isomorphism on the actual
fixed-stage Yoneda Hom from a bounded finite projective complex to
Ω^t of a stalk. To reflect boundaries one must also strip the primitive,
which is not generally closed, with its differential kept fixed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31

open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageDifferential stage_d_squared stageComplex)
open OmegaAritySupport31 (arityCeil31 omegaStalk_above_arity31)
open OmegaOrdinaryIngress31 (ordinarySub31 ordinaryCochain31 barIngress31)
open DiagonalTower (Quasi)
open StalkBounded (object)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem strip_relative_to_arity_zero31 (q : ℤ) (t : ℕ)
    (hP : ∀ i : ℤ, Module.Projective R (A.term i).M) :
    ∀ (n : ℕ) (a : Carrier k A B t (q+1)),
      aboveZero31 k (stageDifferential k (A:=A) (B:=B) (q+1) t a) 0 →
      aboveZero31 k a n →
      ∃ y : Carrier k A B t q,
        aboveZero31 k (a - stageDifferential k (A:=A) (B:=B) q t y) 0 := by
  intro n
  induction n with
  | zero =>
    intro a _ hs
    refine ⟨0, ?_⟩
    simpa only [map_zero, sub_zero] using hs
  | succ n ih =>
    intro a ha hs
    obtain ⟨y,hy⟩ := strip_top_arity_relative31 k q n t a hP ha hs
    let a' := a - stageDifferential k (A:=A) (B:=B) q t y
    have ha' : aboveZero31 k (stageDifferential k (A:=A) (B:=B) (q+1) t a') 0 := by
      dsimp only [a']
      rwa [map_sub, stage_d_squared, sub_zero]
    obtain ⟨z,hz⟩ := ih a' ha' hy
    refine ⟨y+z, ?_⟩
    simpa only [a', map_add, sub_sub] using hz

private theorem ordinary_is_arity_zero31 {q : ℤ} {t : ℕ} (a : Carrier k A B t q)
    (ha : a ∈ ordinarySub31 k A B q t) : aboveZero31 k a 0 := by
  intro p hp i
  cases p with
  | zero => omega
  | succ p => exact ha.1 p i

theorem barIngress_omega_stalk_quasi31 (A : BoundedCoh R) (T : Coh R) (t : ℕ)
    (hP : ∀ i : ℤ, Module.Projective R (A.term i).M) :
    Quasi (barIngress31 k A (object T) t) := by
  constructor
  · intro q y hy
    let y₀ : Carrier k A (object T) t (q+1) := y
    have hy₀ : stageDifferential k (A:=A) (B:=object T) (q+1) t y₀ = 0 := hy
    have hyD : aboveZero31 k (stageDifferential k (A:=A) (B:=object T) (q+1) t y₀) 0 := by
      rw [hy₀]
      intro p _ i
      rfl
    have hs : aboveZero31 k y₀ (arityCeil31 A (q+1) t) :=
      fun p hp i => omegaStalk_above_arity31 k A T (q+1) p t hp y₀ i
    obtain ⟨w,hw⟩ := strip_relative_to_arity_zero31 k q t hP (arityCeil31 A (q+1) t) y₀ hyD hs
    let z : Carrier k A (object T) t (q+1) :=
      y₀ - stageDifferential k (A:=A) (B:=object T) q t w
    have hzD : stageDifferential k (A:=A) (B:=object T) (q+1) t z = 0 := by
      dsimp only [z]
      rw [map_sub, hy₀, stage_d_squared, sub_zero]
    have hzAbove : aboveZero31 k (stageDifferential k (A:=A) (B:=object T) (q+1) t z) 0 := by
      rw [hzD]
      intro p _ i
      rfl
    have hz : z ∈ ordinarySub31 k A (object T) (q+1) t :=
      ordinary_of_zero_arity_total31 k (q+1) t z hw hzAbove
    let x : (ordinaryCochain31 k A (object T) t).X (q+1) := ⟨z,hz⟩
    refine ⟨x,Subtype.ext hzD,w,?_⟩
    change y₀ - stageDifferential k (A:=A) (B:=object T) q t w +
      stageDifferential k (A:=A) (B:=object T) q t w = y₀
    exact sub_add_cancel _ _
  · intro q x _ hbd
    obtain ⟨j,hj⟩ : ∃ j : ℤ, j+1=q := ⟨q-1,by omega⟩
    subst q
    obtain ⟨w,hw⟩ := hbd
    let y₀ : Carrier k A (object T) t (j+1) := w
    have hy₀ : stageDifferential k (A:=A) (B:=object T) (j+1) t y₀ = x.val := hw
    have hx : aboveZero31 k x.val 0 := ordinary_is_arity_zero31 k x.val x.property
    have hyD : aboveZero31 k (stageDifferential k (A:=A) (B:=object T) (j+1) t y₀) 0 := by
      rwa [hy₀]
    have hs : aboveZero31 k y₀ (arityCeil31 A (j+1) t) :=
      fun p hp i => omegaStalk_above_arity31 k A T (j+1) p t hp y₀ i
    obtain ⟨z,hz⟩ := strip_relative_to_arity_zero31 k j t hP (arityCeil31 A (j+1) t) y₀ hyD hs
    let y₁ : Carrier k A (object T) t (j+1) :=
      y₀ - stageDifferential k (A:=A) (B:=object T) j t z
    have hy₁ : stageDifferential k (A:=A) (B:=object T) (j+1) t y₁ = x.val := by
      dsimp only [y₁]
      rw [map_sub, hy₀, stage_d_squared, sub_zero]
    have hy₁D : aboveZero31 k (stageDifferential k (A:=A) (B:=object T) (j+1) t y₁) 0 := by
      rwa [hy₁]
    have hyOrd : y₁ ∈ ordinarySub31 k A (object T) (j+1) t :=
      ordinary_of_zero_arity_total31 k (j+1) t y₁ hz hy₁D
    exact ⟨⟨y₁,hyOrd⟩,Subtype.ext hy₁⟩

#print axioms strip_relative_to_arity_zero31
#print axioms barIngress_omega_stalk_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31
end
