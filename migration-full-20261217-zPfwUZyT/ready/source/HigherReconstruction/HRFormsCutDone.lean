import HigherReconstruction.HRFormsAmbient

/-! ## CutAgree -/
/-! Reconciliation of ambient finite coefficients with literal completed
homogeneous Taylor rows, for arbitrary arity and total degrees. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 160000
variable (T : Series P W) (t : Fin r → ℤ) (h : 0<r)

def atFamily (m : ℕ) (x : ∀ i, TotalInputs k I W t n i) :
    ∀ i, AllIn k I W m n (t i) :=
  fun i a => (piece k n a).subtype.lTensor (towerIn k I W (t i-a) m) ((x i a).val m)

theorem raw_integrates (F : HRForms.Row k r) (p e : Fin r → ℤ)
    (m : ℕ) (v : ∀ i, F.Inputs e n i) :
    rawSigned p e (F.raw m) n (fun i =>
      (piece k n (e i)).subtype.lTensor ((F.source i).G m) ((v i).val m)) =
    (F.complete p e n v).val m :=
  (rawSigned_restrict p e (F.raw m) (n:=n) (fun i => (v i).val m)).trans
    (F.complete_at p e v m).symm

#print axioms raw_integrates
theorem cutProfile_at (m : ℕ) (u : Profiles r f) (x : ∀ i, TotalInputs k I W t n i) :
    cutProfile T t h m n u (atFamily t m x) =
      (profileRow T t h n u x).val m := by
  let p := t-extDegrees u
  let e := extDegrees u
  let v : ∀ i, (coded T p h).Inputs e n i := fun i => x i (u.val i).val
  have eq := raw_integrates (coded T p h) p e m (n:=n) v
  let z := (coded T p h).complete p e n v
  exact (congrArg (moveOutput P W m n (profile_sum t u)) eq).trans
    (move_at (P:=P) (W:=W) (n:=n) (profile_sum t u) z m)

#print axioms cutProfile_at
theorem cutRow_at (m f : ℕ) (x : ∀ i, TotalInputs k I W t n i) :
    cutRow T t h m n f (atFamily t m x) =
      (totalRow T t h n f x).val m := by
  change _ = HRForms.project (U:=Forms k n) (towerOut P W ((∑ i,t i)-f))
    (downOut P W ((∑ i,t i)-f)) m (totalRow T t h n f x)
  rw [cutRow,totalRow,MultilinearMap.sum_apply,MultilinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun u _ => cutProfile_at T t h m u x

#print axioms cutRow_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
