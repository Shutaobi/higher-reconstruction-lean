import HigherReconstruction.DiagonalBRTVCWFreeLineBarAppend31
import HigherReconstruction.DiagonalBRTVCWOmegaArityZeroEquivariance31

/-! The actual arity-one normalized Chen--Wang coboundary for a free
source line. The primitive uses the same unsigned append of the final
coefficient to the reduced letters, with target any actual Ω-stage. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31

open scoped BigOperators
open FreeLineContraction31 (freeLine)
open GenericRaw (RowAt eps)
open GenericTensorDescend (coface coface_pure ext_packed)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable {N : Coh R}
local notation "L" => freeLine R
local notation "snocR" => (@Fin.snoc _ (fun _ => R))
local notation "consR" => (@Fin.cons _ (fun _ => R))

omit [CommRing R] in
private theorem singletonWord31 (w : Fin 1 → R) : (fun _ : Fin 1 => w 0) = w :=
  funext fun i => congrArg w (Fin.ext (by omega))

theorem coface_one_evaluation31 (t : ℕ) (g : RowAt k L N 1 t)
    (r a : R) (x : stage k L 0) :
    coface k R L (N:=N) 1 t g (GenericRaw.pack k L 2 (consR r (fun _ : Fin 1 => a)) x) =
      -(StalkStages.acts k N t r (g (GenericRaw.pack k L 1 (fun _ => a) x))) +
        g (GenericRaw.pack k L 1 (fun _ => r * a) x) -
        g (GenericRaw.pack k L 1 (fun _ => r) (action k L a x)) := by
  let w : Fin 2 → R := consR r (fun _ : Fin 1 => a)
  change coface k R L (N:=N) 1 t g (GenericRaw.pack k L 2 w x) = _
  rw [coface_pure]
  change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k L 1 (Fin.tail w) x))) +
    (∑ i : Fin 1, eps k i.val • g (GenericRaw.pack k L 1 (GenericRaw.merge 1 i w) x)) +
    eps k 1 • g (GenericRaw.actedWord k L 1 w x) = _
  have hfirst : w 0 = r := Fin.cons_zero ..
  have htail : Fin.tail w = (fun _ : Fin 1 => a) := Fin.tail_cons ..
  have hmerge : GenericRaw.merge 1 0 w = (fun _ : Fin 1 => r * a) := by
    change GenericRaw.merge (0+1) 0 (consR r (fun _ : Fin (0+1) => a)) = _
    rw [GenericRaw.merge_zero_cons]
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, Fin.cons_zero]
  have hright : GenericRaw.actedWord k L 1 w x = GenericRaw.pack k L 1 (fun _ => r) (action k L a x) := by
    change GenericRaw.actedWord k L (0+1) (consR r (fun _ : Fin (0+1) => a)) x = _
    rw [GenericRaw.actedWord_cons, GenericRaw.pack_succ]
    rfl
  have hsign : eps k 1 = -1 := by
    rw [show (1 : ℕ) = 0+1 from rfl, GenericRaw.eps_succ, GenericRaw.eps_zero]
  simp only [hfirst, htail, Fin.sum_univ_one, Fin.val_zero, GenericRaw.eps_zero,
    one_smul, hmerge, hsign, neg_smul, hright, sub_eq_add_neg]

private theorem contract_zero_read31 (t : ℕ) (g : RowAt k L N 1 t) (x : stage k L 0) :
    rightContract31 k R 0 t g x =
      g (GenericRaw.pack k L 1 (fun _ => (show R from x)) (show stage k L 0 from (1 : R))) := by
  let w : Fin 0 → R := fun i => Fin.elim0 i
  have e := rightContract_pack31 k R 0 t g w x
  change rightContract31 k R 0 t g x = _ at e
  have hword : snocR w (show R from x) = (fun _ : Fin 1 => (show R from x)) :=
    Fin.snoc_zero w (show R from x)
  rw [GenericRaw.eps_zero, one_smul, hword] at e
  exact e

theorem coface_one_closed_primitive31 (t : ℕ) (g : RowAt k L N 1 t)
    (hg : coface k R L (N:=N) 1 t g = 0) :
    coface k R L (N:=N) 0 t (rightContract31 k R 0 t g) = g := by
  apply ext_packed k R L (stage k N t) 1
  intro w x
  let r := w 0
  let one : stage k L 0 := (1 : R)
  have hw : (fun _ : Fin 1 => r) = w := singletonWord31 R w
  have ha : (show R from action k L r x) = r * (show R from x) := rfl
  have hx : action k L (show R from x) one = x := by
    change (show R from x) * 1 = (show R from x)
    exact mul_one _
  have e := coface_one_evaluation31 k R t g r (show R from x) one
  rw [hg, LinearMap.zero_apply, hx, hw] at e
  rw [OmegaArityZero31.coface_zero_evaluation31, contract_zero_read31, contract_zero_read31]
  change -(StalkStages.acts k N t r
      (g (GenericRaw.pack k L 1 (fun _ => (show R from x)) one))) +
    g (GenericRaw.pack k L 1 (fun _ => (show R from action k L r x)) one) =
      g (GenericRaw.pack k L 1 w x)
  rw [ha]
  exact sub_eq_zero.mp e.symm

#print axioms coface_one_evaluation31
#print axioms coface_one_closed_primitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
