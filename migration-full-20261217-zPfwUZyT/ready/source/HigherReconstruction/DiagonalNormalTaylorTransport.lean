import HigherReconstruction.DiagonalNormalTaylorCriterion
import HigherReconstruction.DiagonalNormalCutTaylor
import HigherReconstruction.OddRoofPolyCut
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

open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal

open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
variable (B : Palette k I) (z : Labels I) (W : ℕ) (U : ℤ → Poly k I → Arrays B)

/-- Pull the verified signed slice comparison across a coefficient
identification which actually intertwines the Hochschild differentials.
Only its action on each positive weight tail is required. -/
theorem throughSigned
    (Y : ∀ r d : ℤ, (tailTarget k I W r).X d ≃ₗ[k] tail B .even W r (d-1))
    (hy : ∀ r d (v : (tailTarget k I W r).X d),
      (Y r (d+1) ((tailTarget k I W r).d d v)).val =
        dAt B .even (d-1) (Y r d v).val)
    (hU : ∀ r : ℤ, 1≤r → ∀ (d : ℤ) (x : Weight.space k I W (d-1) r),
      U (d-1) x.val = (Y r d ((tailFirst B W r).app d (cutEquiv z W r d x))).val) :
    TailQuasi B W U := by
  have liftU (r : ℤ) (hr : 1≤r) (p : ℤ) (x : Weight.space k I W (p+1-1) r) :
      U p x.val = (Y r (p+1) ((tailFirst B W r).app (p+1)
        (cutEquiv z W r (p+1) x))).val :=
    (congrArg (fun q => U q x.val) (show p=p+1-1 by omega)).trans (hU r hr (p+1) x)
  constructor
  · intro r p x hr hx
    let a : Weight.space k I W (p+1-1) r := ⟨x,by rw [add_sub_cancel_right];exact hx⟩
    let v := (tailFirst B W r).app (p+1) (cutEquiv z W r (p+1) a)
    have e : U p x = (Y r (p+1) v).val := liftU r hr p a
    rw [e]
    constructor
    · have t := (Y r (p+1) v).property
      exact (congrArg (fun j => (Y r (p+1) v).val ∈ tail B .even W r j)
        (show p+1-1=p by omega)).mp t
    · have c : (tailTarget k I W r).d (p+1) v = 0 := by
        dsimp only [v]
        rw [Chain.comm,show (tailSource k I W r).d (p+1) (cutEquiv z W r (p+1) a)=0 from rfl,map_zero]
      have t := hy r (p+1) v
      rw [c,map_zero] at t
      exact (congrArg (fun q => dAt B .even q (Y r (p+1) v).val)
        (show p=p+1-1 by omega)).trans t.symm
  · intro r p y hr dy cy
    let a : tail B .even W r (p+1-1) := ⟨y,by rw [add_sub_cancel_right];exact dy⟩
    obtain ⟨v,hv⟩ := (Y r (p+1)).surjective a
    have e : (Y r (p+1) v).val = y := congrArg Subtype.val hv
    have cv : (tailTarget k I W r).d (p+1) v = 0 := by
      apply (Y r (p+1+1)).injective
      rw [map_zero]
      apply Subtype.ext
      rw [hy,e,add_sub_cancel_right,cy]
      rfl
    obtain ⟨u,_,t,et⟩ := (tail_quasi B W r).lift p v cv
    obtain ⟨x,rfl⟩ := (cutEquiv (k:=k) z W r (p+1)).surjective u
    have dx : x.val ∈ Weight.space k I W p r := by
      have a' := x.property
      exact (congrArg (fun j => x.val ∈ Weight.space k I W j r)
        (show p+1-1=p by omega)).mp a'
    refine ⟨x.val,dx,(Y r p t).val,(Y r p t).property,?_⟩
    rw [liftU r hr p x,← hy,← Submodule.coe_add,← map_add,et,e]
  · intro r p x b hr dx db hx
    let a : Weight.space k I W (p+1-1) r := ⟨x,by rw [add_sub_cancel_right];exact dx⟩
    obtain ⟨t,ht⟩ := (Y r p).surjective ⟨b,db⟩
    have e : (Y r p t).val = b := congrArg Subtype.val ht
    have h : (tailTarget k I W r).d p t =
        (tailFirst B W r).app (p+1) (cutEquiv z W r (p+1) a) := by
      apply (Y r (p+1)).injective
      apply Subtype.ext
      rw [hy,e,← liftU r hr p a]
      exact hx.symm
    obtain ⟨w,ew⟩ := (tail_quasi B W r).detect p (cutEquiv z W r (p+1) a) rfl ⟨t,h⟩
    have za : a = 0 := by
      apply (cutEquiv (k:=k) z W r (p+1)).injective
      rw [map_zero,← ew]
      rfl
    exact congrArg Subtype.val za

#print axioms throughSigned
end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
