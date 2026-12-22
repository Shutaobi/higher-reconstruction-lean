import HigherReconstruction.DiagonalNormalBigrade
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

theorem targetPart_iff (f : Forms k I d) :
    f ∈ targetPart k I α s d ↔
      (∀ (n : ℕ) (e : Fin n → ℕ) (v : Fin n → Exterior k I),
        (∀ i, v i ∈ exactX k I (e i)) →
        (readLarge (regular (evenBar k I)) d f n).val (letterTensor v) ∈
          exteriorPart k I (α+∑ i,(e i:ℤ))) ∧
      (∀ (n : ℕ), d-(n:ℤ) ∉ s → readLarge (regular (evenBar k I)) d f n = 0) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro n e v hv
      exact (change_words simultaneous f).mp h.1 n (fun i => (e i:ℤ)) v fun i => by
        rw [exterior_at];exact hv i
    · intro n hn
      change words _ n d (f n)=0
      rw [h.2 n hn,map_zero]
  · rintro ⟨h,g⟩
    refine ⟨(change_words simultaneous f).mpr ?_,?_⟩
    · intro n e v hv
      by_cases b : ∀ i, 0 ≤ e i
      · have b' (i : Fin n) : v i ∈ exactX k I (e i).toNat := by
          have t := hv i
          change v i ∈ exteriorPart k I (e i) at t
          rwa [exteriorPart,if_pos (b i)] at t
        have c := h n (fun i => (e i).toNat) v b'
        simp only [Int.toNat_of_nonneg (b _)] at c
        exact c
      · obtain ⟨i,hi⟩ := not_forall.mp b
        have z := hv i
        change v i ∈ exteriorPart k I (e i) at z
        rw [exteriorPart,if_neg hi,Submodule.mem_bot] at z
        have w : letterTensor (k:=k) v = 0 := by
          apply (PiTensorProduct.tprod k).map_coord_zero i
          rw [z,map_zero]
        rw [w,map_zero];exact Submodule.zero_mem _
    · intro n hn
      apply (words (regular (evenBar k I)) n d).injective
      rw [map_zero];exact g n hn

theorem sourcePart_iff (a : Cells k I d) :
    a ∈ sourcePart k I α s d ↔
      (∀ n (m : Cell I n), (a n).val m ∈ exteriorPart k I (α+n-(m.count none:ℤ))) ∧
      ∀ n : ℕ, d-(n:ℤ) ∉ s → a n = 0 := Iff.rfl

/-- Products here are literal dependent products. Every component has
its own differential and support constraint. -/
def assemble (F : ℤ → Cochain.{0,0} k) : Cochain k where
  X d := ∀ α, (F α).X d
  d d := {
    toFun x α := (F α).d d (x α)
    map_add' _ _ := funext fun α => map_add ((F α).d d) _ _
    map_smul' _ _ := funext fun α => map_smul ((F α).d d) _ _ }
  dd _ _ := funext fun α => (F α).dd _ _

def assembled {F G : ℤ → Cochain.{0,0} k} (f : ∀ α, Chain (F α) (G α)) :
    Chain (assemble F) (assemble G) where
  app d := {
    toFun x α := (f α).app d (x α)
    map_add' _ _ := funext fun α => map_add ((f α).app d) _ _
    map_smul' _ _ := funext fun α => map_smul ((f α).app d) _ _ }
  comm _ _ := funext fun α => (f α).comm _ _

omit [CharZero k] in
theorem assembled_quasi {F G : ℤ → Cochain.{0,0} k} {f : ∀ α, Chain (F α) (G α)}
    (h : ∀ α, Quasi (f α)) : Quasi (assembled f) where
  lift := by
    intro d y hy
    have H (α : ℤ) := (h α).lift d (y α) (congrFun hy α)
    choose x hx b hb using H
    exact ⟨x,funext hx,b,funext hb⟩
  detect := by
    rintro d x hx ⟨w,hw⟩
    have H (α : ℤ) := (h α).detect d (x α) (congrFun hx α) ⟨w α,congrFun hw α⟩
    choose z hz using H
    exact ⟨z,funext hz⟩

def allowed (M r α : ℤ) : Set ℤ := {δ | r ≤ -M * δ + α}

def tailSource (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (M r : ℤ) :
    Cochain k := assemble fun α => source k I α (allowed M r α)

def tailTarget (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (M r : ℤ) :
    Cochain k := assemble fun α => target k I α (allowed M r α)

#print axioms targetPart_iff
#print axioms assembled_quasi
#print axioms tailTarget
end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

theorem lift_both {a : Cells k I d} (ha : a ∈ sourcePart k I α s d) :
    ∃ f : Forms k I d, f ∈ targetPart k I α s d ∧ (ordinaryHH k I).d d f=0 ∧
      restrict k I d f = a := by
  let N := regular (evenBar k I)
  let F := comparison k I
  let x := (readSmall N d).symm a
  let g := F.inverse.back.pull N d x
  have mg : Complex.Mask s g := by
    apply Complex.Mask.pull
    intro n hn
    apply (cells N I n d).injective
    rw [map_zero]
    change readSmall N d ((readSmall N d).symm a) n = 0
    rw [LinearEquiv.apply_symm_apply]
    exact ha.2 n hn
  have cg : (normalized (evenBar k I)).differential N (rfl : d+1=d+1) g = 0 := by
    dsimp only [g]
    rw [Complex.Arrow.pull_diff]
    have z : (dividedComplex k I).differential N (rfl : d+1=d+1) x = 0 :=
      silent k I d x
    rw [z,map_zero]
  have hg : restrict k I d g = a := by
    change readSmall N d (F.pull N d (F.inverse.back.pull N d x)) = a
    rw [F.pull_back (silent k I)]
    exact LinearEquiv.apply_symm_apply _ _
  refine ⟨sliceAt simultaneous α g,⟨slice_pure _ _ _,mg.slice _ _⟩,
    slice_closed simultaneous same_sign α cg,?_⟩
  funext n
  apply Subtype.ext
  funext m
  rw [restrict_slice,hg,Components.extract_at _ _ (ha.1 n m),if_pos rfl]

theorem primitive_both {f : Forms k I (d+1)} (h : f ∈ targetPart k I α s (d+1))
    (hf : (ordinaryHH k I).d (d+1) f=0) (hz : restrict k I (d+1) f = 0) :
    ∃ y : Forms k I d, y ∈ targetPart k I α s d ∧ (ordinaryHH k I).d d y = f := by
  let N := regular (evenBar k I)
  let F := comparison k I
  have zero : F.pull N (d+1) f = 0 := by
    apply (readSmall N (d+1)).injective
    rw [map_zero];exact hz
  obtain ⟨z,hz',ez⟩ := F.masked_primitive f hf h.2 zero (rfl : d+1=d+1)
  refine ⟨sliceAt simultaneous α z,⟨slice_pure _ _ _,hz'.slice _ _⟩,?_⟩
  change (normalized (evenBar k I)).differential N rfl (sliceAt simultaneous α z) = f
  rw [← slice_diff simultaneous same_sign,ez,slice_fixed simultaneous h.1]

theorem restriction_quasi (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (α : ℤ) (s : Set ℤ) : Quasi (restriction k I α s) where
  lift := by
    intro d y _
    obtain ⟨f,hf,e,u⟩ := lift_both (α:=α) (s:=s) (d:=d+1) (a:=y.val) y.property
    refine ⟨⟨f,hf⟩,Subtype.ext e,0,?_⟩
    rw [map_zero,add_zero]
    exact Subtype.ext u
  detect := by
    rintro d x hx ⟨z,hz⟩
    have zero : restrict k I (d+1) x.val = 0 :=
      congrArg (fun t : ↥(sourcePart k I α s (d+1)) => t.val) hz.symm
    obtain ⟨w,hw,e⟩ := primitive_both (α:=α) (s:=s) (d:=d) (f:=x.val) x.property
      (congrArg (fun t : ↥(targetPart k I α s (d+1+1)) => t.val) hx) zero
    exact ⟨⟨w,hw⟩,Subtype.ext e⟩

def tailRestriction (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (M r : ℤ) :
    Chain (tailTarget k I M r) (tailSource k I M r) :=
  assembled (fun α => restriction k I α (allowed M r α))

theorem tailRestriction_quasi (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (M r : ℤ) : Quasi (tailRestriction k I M r) :=
  assembled_quasi (f:=fun α => restriction k I α (allowed M r α))
    fun α => restriction_quasi k I α (allowed M r α)

#print axioms lift_both
#print axioms primitive_both
#print axioms restriction_quasi
#print axioms tailRestriction_quasi
end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
