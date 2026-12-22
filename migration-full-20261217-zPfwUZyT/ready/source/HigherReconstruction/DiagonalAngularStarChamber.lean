import HigherReconstruction.DiagonalAngularStarFirst
import HigherReconstruction.HHAngularGraphSchedule
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

/- The n! chambers are disjoint off the diagonal. We prove that pointwise,
   without putting finiteness, symmetry or a domain partition into the graph table. -/
variable [LinearOrder K]

omit [Field K] in
theorem sorted_perm (x : Fin n → K) (h : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) := by
  let s := Finset.univ.image x
  have hs : s.card = n := (Finset.card_image_of_injective _ h).trans (Fintype.card_fin n)
  let f := s.orderEmbOfFin hs
  have hr (i : Fin n) : ∃ j, x j = f i := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨j,e⟩
  choose g hg using hr
  have ig : Function.Injective g := by
    intro i j e
    exact f.injective ((hg i).symm.trans ((congrArg x e).trans (hg j)))
  let σ := Equiv.ofBijective g ⟨ig,Finite.surjective_of_injective ig⟩
  have ef : x ∘ σ = f := funext hg
  refine ⟨σ,?_,?_⟩
  · change StrictMono (x ∘ σ)
    rw [ef]
    exact f.strictMono
  intro ρ hρ
  have eρ : x ∘ ρ = f := Finset.orderEmbOfFin_unique hs
    (fun i => Finset.mem_image.mpr ⟨ρ i,Finset.mem_univ _,rfl⟩) hρ
  apply Equiv.ext
  intro i
  exact h (congrFun (eρ.trans ef.symm) i)

def cauchy (t : K) : K := 2 / (t^2 + 1)

def kernel (x : Fin n → K) : K := ∏ i, cauchy (x i)

def chamber (x : Fin n → K) : K := if StrictMono x then kernel x else 0

def distinctKernel (x : Fin n → K) : K := if Function.Injective x then kernel x else 0

omit [LinearOrder K] in
theorem kernel_reorder (x : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    kernel (x ∘ σ) = kernel x :=
  Equiv.prod_comp σ (fun i => cauchy (x i))

theorem chamber_partition (x : Fin n → K) :
    (∑ σ : Equiv.Perm (Fin n), chamber (x ∘ σ)) = distinctKernel x := by
  rw [distinctKernel]
  by_cases h : Function.Injective x
  · obtain ⟨σ,hs,hu⟩ := sorted_perm x h
    rw [if_pos h,Finset.sum_eq_single_of_mem σ (Finset.mem_univ _),chamber,if_pos hs,
      kernel_reorder]
    intro ρ _ ne
    exact if_neg (fun hm => ne (hu ρ hm))
  rw [if_neg h]
  apply Finset.sum_eq_zero
  intro σ _
  rw [chamber,if_neg]
  intro hm
  apply h
  intro i j e
  apply σ.symm.injective
  exact hm.injective (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e)

def project (x : OpenChart K 0 n) : Fin n → K := fun i => x.val (.inr i)

def orderedEquiv (pos : (0:K) < 1) (n : ℕ) :
    OpenChart K 0 n ≃ {x : Fin n → K // StrictMono x} where
  toFun x := ⟨project x,x.property.2.2⟩
  invFun x := ⟨x.val ∘ down n, fun i => by
    have e : i = 0 := by omega
    subst i
    exact pos, fun i j _ => by omega, x.property⟩
  left_inv x := by
    apply Subtype.ext
    funext e
    rcases e with ⟨i,_⟩|i
    · exact Fin.elim0 i
    rfl
  right_inv x := rfl

#print axioms sorted_perm
#print axioms kernel_reorder
#print axioms chamber_partition
#print axioms orderedEquiv

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

