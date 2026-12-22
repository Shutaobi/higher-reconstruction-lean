import HigherReconstruction.HHAngularCFSuffix

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross


def duals (a : Axis b I → ℕ) : Vertex b m → ℤ :=
  Sum.elim (fun i => -(a (i,none):ℤ)) (fun _ => 0)

variable (G : Graph b m) (c : Colour b m I)

/-- The degree of the remaining dual monomial at every vertex. -/
def Fits (a : Axis b I → ℕ) (l : List (Slot b m)) : Prop :=
  ∀ v, duals a v = waiting G c l v

theorem full_slots : (reverseSlots b m).toFinset = univ := by
  ext e; simp [slots_total]

theorem initial_fits (a : Profile b I) (h : binds G c a) :
    Fits G c (stock a) (reverseSlots b m) := by
  rintro (i|j)
  · simp only [duals,Sum.elim_inl,waiting,full_slots,pending,Sum.inl.injEq,dual_debit,stock,
      ← (h i).2,Int.toNat_natCast]
  · simp [duals,waiting,pending]

theorem initial_charge (d₀ : Vertex b m → ℤ) :
    current G c d₀ (reverseSlots b m) = d₀ := by
  funext v
  simp [current,full_slots]

variable {G c} {a : Axis b I → ℕ} {l : List (Slot b m)} {e : Slot b m}

theorem duals_step (h : 0 < a (site G c e)) (v : Vertex b m) :
    duals (remaining a (site G c e)) v = duals a v - pending G c e v := by
  rcases v with i|j
  · by_cases s : G.src e = i
    · subst i
      cases t : c e with
      | none =>
        simp only [site,t] at h
        simp [duals,remaining,site,t,pending,dual,axisDegree]
        omega
      | some x => simp [duals,remaining,site,t,pending,dual,axisDegree]
    · simp [duals,remaining,site,pending,s,Ne.symm s]
  · simp [duals,pending]

theorem Fits.step (h : Fits G c a (e::l)) (s : Suffix (e::l)) (x : 0 < a (site G c e)) :
    Fits G c (remaining a (site G c e)) l := by
  intro v
  rw [duals_step x,h,waiting_step G c s,add_sub_cancel_left]

theorem Fits.degree (h : Fits G c a (e::l)) (s : Suffix (e::l))
    (d₀ : Vertex b m → ℤ) (v : Vertex b m) :
    current G c d₀ (e::l) v + duals a v =
      body G c d₀ e v + remains G c e v := by
  rw [h,waiting_at G c s,current_at G c d₀ s]

#print axioms initial_fits
#print axioms initial_charge
#print axioms duals_step
#print axioms Fits.step
#print axioms Fits.degree
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
