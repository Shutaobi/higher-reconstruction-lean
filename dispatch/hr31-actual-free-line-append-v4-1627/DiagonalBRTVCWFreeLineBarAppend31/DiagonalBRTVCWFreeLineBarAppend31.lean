import HigherReconstruction.DiagonalBRTVSYStalkFreeLineContraction31

/-! The unsigned extra right degeneracy for the actual normalized bar
source of the original free-line stalk. It moves the last coefficient
to a reduced letter and replaces its former slot by 1. The shape is
verified on arbitrary raw words in the original tensor carrier. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
open scoped TensorProduct
open FreeLineContraction31 (freeLine epsAtOne epsAtOne_apply)
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
local notation "L" => freeLine R
local notation "snocR" => (@Fin.snoc _ (fun _ => R))
local notation "consR" => (@Fin.cons _ (fun _ => R))

def appendUnit31 : ∀ p : ℕ, stage k L p →ₗ[k] stage k L (p+1)
  | 0 => -epsAtOne k R
  | p+1 => (appendUnit31 p).lTensor (Reduced k R)

omit [Algebra k R] [Field k] [CommRing R] in
private theorem snoc_dismantle31 {p : ℕ} (w : Fin (p+1) → R) (a : R) :
    snocR w a = consR (w 0) (snocR (Fin.tail w) a) := by
  have h : consR (w 0) (Fin.tail w) = w := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Fin.cons_zero ..
    · exact Fin.cons_succ ..
  calc
    _ = snocR (consR (w 0) (Fin.tail w)) a :=
      congrArg (fun w' : Fin (p+1) → R => snocR w' a) h.symm
    _ = _ := (Fin.cons_snoc_eq_snoc_cons (w 0) (Fin.tail w) a).symm

theorem appendUnit_pack31 (p : ℕ) (w : Fin p → R) (x : stage k L 0) :
    appendUnit31 k R p (GenericRaw.pack k L p w x) =
      GenericRaw.pack k L (p+1) (snocR w (show R from x)) (show stage k L 0 from (1 : R)) := by
  induction p with
  | zero =>
    rw [GenericRaw.pack_succ]
    change (-epsAtOne k R) x =
      (letter k ((snocR w (show R from x)) 0)) ⊗ₜ[k] (show stage k L 0 from (1 : R))
    rw [Fin.snoc_zero]
    change -(FreeLineContraction31.epsAtOne k R x) =
      (letter k (show R from x)) ⊗ₜ[k] (show stage k L 0 from (1 : R))
    exact (congrArg (fun y : stage k L 1 => -y)
      (FreeLineContraction31.epsAtOne_apply k R x)).trans (neg_neg _)
  | succ p ih =>
    calc
      _ = GenericRaw.insert k L (p+1) (w 0) (appendUnit31 k R p (GenericRaw.pack k L p (Fin.tail w) x)) := by
        rw [GenericRaw.pack_succ]
        rfl
      _ = GenericRaw.insert k L (p+1) (w 0)
          (GenericRaw.pack k L (p+1) (snocR (Fin.tail w) (show R from x)) (show stage k L 0 from (1 : R))) :=
        congrArg (GenericRaw.insert k L (p+1) (w 0)) (ih (Fin.tail w))
      _ = _ := by
        rw [snoc_dismantle31 R, GenericRaw.pack_succ k L (p+1), Fin.cons_zero, Fin.tail_cons]

variable {N : Coh R}

/-- The signed cochain candidate. Here p is the output arity and
the incoming cochain is at arity p+1. -/
def rightContract31 (p t : ℕ) (g : RowAt k L N (p+1) t) : RowAt k L N p t :=
  GenericRaw.eps k p • g.comp (appendUnit31 k R p)

theorem rightContract_pack31 (p t : ℕ) (g : RowAt k L N (p+1) t)
    (w : Fin p → R) (x : stage k L 0) :
    rightContract31 k R p t g (GenericRaw.pack k L p w x) =
      GenericRaw.eps k p •
        g (GenericRaw.pack k L (p+1) (snocR w (show R from x)) (show stage k L 0 from (1 : R))) := by
  change GenericRaw.eps k p • g (appendUnit31 k R p (GenericRaw.pack k L p w x)) = _
  rw [appendUnit_pack31]

#print axioms appendUnit_pack31
#print axioms rightContract_pack31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
