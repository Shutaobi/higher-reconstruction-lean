import HigherReconstruction.HRFormsAtoms
import HigherReconstruction.HRFormsReindex
import HigherReconstruction.HRFormsStem
import HigherReconstruction.HRFormsCutDone

/-! ## Unpack -/
/-! For one cut and a chosen exterior bound, use a *single* finite
alphabet in all arities. Its words give precisely the undivided
coefficients of onForms. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 95000
namespace Pieces
variable (o : Weight.Labels I) (x : (polyOps k o W).Zero n) {j b : ℕ}

def Matches (m b : ℕ) (u : Fin j → ZeroSeed k I W n) : Prop :=
  ∀ a ≤ b, baseInput o x m a = (∑ i, (u i).liftAt m) a

theorem alphabet (m b : ℕ) :
    ∃ l : ℕ, ∃ u : Fin l → ZeroSeed k I W n, Matches o x m b u :=
  finite_expansion (t:=0) (m:=m) (k:=k) (I:=I) (W:=W) (n:=n) b
    (fun a => (transport k o W n x a).val m)

variable [CharZero k] (T : Series P W)
def pack (m : ℕ) (w : List (ZeroSeed k I W n)) : (hochOps P W).AtZero m n :=
  fun f => if extD w = f then view P W m n (-(f:ℤ)+1) (value w T) else 0

theorem pack_nil (m : ℕ) : pack T m ([] : List (ZeroSeed k I W n)) = 0 := by
  funext a
  simp [pack,value_nil]

theorem atom_pack (m f a : ℕ) (z : Fin (a+1) → ZeroSeed k I W n) :
    moveOutput P W m n (gradeZero f a)
      (cutRow T (fun _ : Fin (a+1) => 0) (Nat.succ_pos a) m n f
        (fun i => (z i).liftAt m)) = pack T m (List.ofFn z) f := by
  rw [pack,extD_fn,value_fn,cut_seed T (fun _ : Fin (a+1) => 0) (Nat.succ_pos a) m f z]
  split
  · exact move_view _ _
  · exact map_zero _

theorem coeff_raw (m f a : ℕ) :
    coeff o T x m (a+1) f = moveOutput P W m n (gradeZero f a)
      (cutRow T (fun _ : Fin (a+1) => 0) (Nat.succ_pos a) m n f
        (fun _ => baseInput o x m)) := by
  have h := cutRow_at T (fun _ : Fin (a+1) => 0) (Nat.succ_pos a) m f
    (n:=n) (fun _ => transport k o W n x)
  exact ((congrArg (moveOutput P W m n (gradeZero f a)) h).trans
    (move_at (gradeZero f a) _ m)).symm

theorem coeff_split (u : Fin j → ZeroSeed k I W n) (hu : Matches o x m b u)
    (hf : f ≤ b) (r : ℕ) :
    coeff o T x m r f =
      ∑ z : Fin r → Fin j, pack T m (List.ofFn (u ∘ z)) f := by
  cases r with
  | zero => simp [coeff,pack_nil]
  | succ a =>
    let t : Fin (a+1) → ℤ := fun _ => 0
    let S := fun _ : Fin (a+1) => ∑ i, (u i).liftAt m
    have hs := cut_congr_prefix T t (Nat.succ_pos a) f (fun _ => baseInput o x m) S
      (fun _ i hi => hu i (le_trans hi hf))
    have hsum := (cutRow T t (Nat.succ_pos a) m n f).map_sum
      (α:=fun _ => Fin j) (fun _ i => (u i).liftAt m)
    rw [coeff_raw,hs,hsum,map_sum]
    exact Finset.sum_congr rfl fun z _ => atom_pack T m f a (u ∘ z)

#print axioms alphabet
#print axioms atom_pack
#print axioms coeff_raw
#print axioms coeff_split
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## Input -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 95000

variable (o : Weight.Labels I)

theorem regrade_window {p q : ℤ} (h : p=q) (v : Weight.Pos k I W p)
    (w : Weight.Pos k I W q) (hv : v.val=w.val) (a : Forms k n) :
    (polyOps k o W).regrade m n h (Weight.window k I W p m v ⊗ₜ[k] a) =
      Weight.window k I W q m w ⊗ₜ[k] a := by
  subst q
  rw [Subtype.ext hv]
  rfl

theorem regrade_transport {p q : ℤ} (h : p=q) (a : ℕ)
    (x : (vectors k I W p).Limit (piece k n a)) (m : ℕ) :
    (polyOps k o W).regrade m n (congrArg (·+1) h.symm)
      ((piece k n a).subtype.lTensor (towerIn k I W q m) ((alignIn k I W n a h x).val m)) =
      (piece k n a).subtype.lTensor (towerIn k I W p m) (x.val m) := by
  subst q; rfl

theorem source_slice (x : (polyOps k o W).Zero n) (m a : ℕ) :
    (polyOps k o W).slice x m a =
      (polyOps k o W).regrade m n (show 0-(a:ℤ)+1 = -(a:ℤ)+1 by omega)
        (baseInput o x m a) :=
  (regrade_transport o (zero_sub (a:ℤ)).symm a (x a) m).symm

namespace Seed
def rootV (z : Seed k I W n 0) : Weight.Pos k I W (-(z.a:ℤ)+1) :=
  ⟨z.v.val, by rw [← zero_sub (z.a:ℤ)]; exact z.v.property⟩

def nextV (z : Seed k I W n 1) : Weight.Pos k I W (-(z.a:ℤ)+1+1) :=
  ⟨z.v.val, by rw [show -(z.a:ℤ)+1+1 = 1-z.a+1 by omega]; exact z.v.property⟩

def present (m : ℕ) (z : Seed k I W n 0) : (polyOps k o W).AtZero m n :=
  (polyOps k o W).put m n z.a (Weight.window k I W (-(z.a:ℤ)+1) m z.rootV ⊗ₜ[k] z.ω.val)

def presentOne (m : ℕ) (z : Seed k I W n 1) : (polyOps k o W).AtOne m n :=
  Pi.single z.a (Weight.window k I W (-(z.a:ℤ)+1+1) m z.nextV ⊗ₜ[k] z.ω.val)

theorem present_at (m a : ℕ) (z : Seed k I W n 0) :
    present o m z a =
      (polyOps k o W).regrade m n (show 0-(a:ℤ)+1 = -(a:ℤ)+1 by omega)
        (z.liftAt m a) := by
  by_cases e : a=z.a
  · subst a
    rw [present,Ops.put_hit,Seed.hit]
    exact (regrade_window o _ z.v z.rootV rfl z.ω.val).symm
  · rw [present,Ops.put_miss _ _ e,Seed.miss _ _ _ e,map_zero]

theorem mark_at (m : ℕ) (z : Seed k I W n 1) :
    markInput k o W m n (presentOne o m z) = z.liftAt m := by
  funext a
  change (polyOps k o W).regrade m n (show -(a:ℤ)+1+1 = (1-a)+1 by omega)
    (presentOne o m z a) = _
  by_cases e : a=z.a
  · subst a
    rw [presentOne,Pi.single_eq_same,Seed.hit]
    exact regrade_window o _ z.nextV z.v rfl z.ω.val
  · rw [presentOne,Pi.single_eq_of_ne e,map_zero,Seed.miss _ _ _ e]

end Seed
#print axioms source_slice
#print axioms Seed.present_at
#print axioms Seed.mark_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
