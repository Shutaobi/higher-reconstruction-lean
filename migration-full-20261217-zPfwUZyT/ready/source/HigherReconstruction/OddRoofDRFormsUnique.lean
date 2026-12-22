import HigherReconstruction.OddRoofDRFormsPure

/-! A universal property, not a finite-alphabet expansion. The pure law
on the literal Taylor rows at each cut is necessary and sufficient. By
separation this determines the output on *arbitrary* completed form inputs,
without any uniform bound on polynomial degrees in the inverse limit. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Collector.TargetInvariant.SumLength
open scoped TensorProduct
set_option Elab.async false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W n m r : ℕ}
variable (T : Series P W) (p e : Fin r → ℤ) (hs : Swap T) (h : 0<r)
local notation "F" => coded T p h

def IsTaylorLevel (m n : ℕ) (A : MultilinearMap k
    (HRForms.Mixed k (fun i => ((F).source i).G m) e n) ((F).target.G m ⊗[k] Forms k n)) : Prop :=
  ∀ (x : ∀ i, Full k I W p i) (a : ∀ i, piece k n (e i)),
    A (fun i => Weight.window k I W (p i+1) m (x i) ⊗ₜ[k] a i) =
      HRForms.atom (B:=(F).target.G m) p e
        ((layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ (positiveRead T p hs h x))
        (fun i => (a i).val)

theorem level_taylor_iff (A : MultilinearMap k
    (HRForms.Mixed k (fun i => ((F).source i).G m) e n) ((F).target.G m ⊗[k] Forms k n)) :
    IsTaylorLevel T p e hs h m n A ↔ A = (F).level p e m n := by
  constructor
  · intro ha
    apply (F).level_unique p e
    intro x a
    let y : ∀ i, Full k I W p i := fun i => rep k I W (p i+1) m (x i)
    have z : (fun i => Weight.window k I W (p i+1) m (y i)) = x :=
      funext fun i => window_rep (x i)
    have w := coded_read T p hs h y m
    rw [z] at w
    have j : (fun i => Weight.window k I W (p i+1) m (y i) ⊗ₜ[k] a i) =
        (fun i => x i ⊗ₜ[k] a i) := by
      funext i
      rw [show Weight.window k I W (p i+1) m (y i) = x i from congrFun z i]
    have eq := ha y a
    rw [j] at eq
    rw [w]
    exact eq
  · rintro rfl x a
    exact completed_pure_taylor T p e hs h x a m

theorem completed_taylor_iff (x : ∀ i, (F).Inputs e n i) (y : (F).Outputs n) :
    y = (F).complete p e n x ↔
      ∀ m : ℕ, ∃ A, IsTaylorLevel T p e hs h m n A ∧
        y.val m = A (fun i => (x i).val m) := by
  constructor
  · rintro rfl m
    exact ⟨(F).level p e m n,(level_taylor_iff T p e hs h _).mpr rfl,rfl⟩
  · intro hy
    apply Subtype.ext
    funext m
    obtain ⟨A,ha,eq⟩ := hy m
    rw [(level_taylor_iff T p e hs h A).mp ha] at eq
    exact eq

#print axioms level_taylor_iff
#print axioms completed_taylor_iff
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
