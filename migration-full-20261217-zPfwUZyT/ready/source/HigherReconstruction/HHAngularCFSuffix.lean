import HigherReconstruction.HHAngularCFDebit
import HigherReconstruction.HHAngularCFDictionary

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


/-- After any number of rightmost operators have acted the slots
still to be processed form a decreasing lower set with no ties. -/
structure Suffix (l : List (Slot b m)) : Prop where
  ordered : l.Pairwise afterSlot
  unique : l.Nodup
  lower : ∀ e ∈ l, ∀ f, position f ≤ position e → f ∈ l

theorem full : Suffix (reverseSlots b m) :=
  ⟨slots_sorted,slots_unique,fun _ _ f _ => slots_total f⟩

variable {l : List (Slot b m)} {e : Slot b m}

theorem Suffix.step (a : Suffix (e::l)) : Suffix l := by
  obtain ⟨e₀,e₁⟩ := List.pairwise_cons.mp a.ordered
  refine ⟨e₁,(List.nodup_cons.mp a.unique).2,?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp (a.lower x (List.mem_cons_of_mem _ hx) y hy) with h|h
  · subst y
    have h := position_injective (le_antisymm (e₀ x hx) hy)
    exact ((List.nodup_cons.mp a.unique).1 (h ▸ hx)).elim
  exact h

theorem Suffix.visible (a : Suffix (e::l)) (x : Slot b m) :
    x ∈ e::l ↔ position x ≤ position e := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with u|u
    · exact u ▸ le_rfl
    · exact (List.pairwise_cons.mp a.ordered).1 x u
  · exact a.lower e List.mem_cons_self x

variable (G : Graph b m) (c : Colour b m I) (d₀ : Vertex b m → ℤ)

def charge (q : Slot b m) (v : Vertex b m) : ℤ :=
  if G.dst q = v then axisDegree (c q) else 0

def pending (q : Slot b m) (v : Vertex b m) : ℤ :=
  if Sum.inl (G.src q) = v then dual c q else 0

def current (l : List (Slot b m)) (v : Vertex b m) : ℤ :=
  d₀ v - ∑ q ∈ l.toFinsetᶜ, charge G c q v

def waiting (l : List (Slot b m)) (v : Vertex b m) : ℤ :=
  ∑ q ∈ l.toFinset, pending G c q v

theorem current_at (a : Suffix (e::l)) (v : Vertex b m) :
    current G c d₀ (e::l) v = body G c d₀ e v := by
  simp only [current,body,charge,← Finset.sum_filter]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter,mem_compl,List.mem_toFinset,a.visible,mem_univ,true_and,not_le]

theorem waiting_at (a : Suffix (e::l)) (v : Vertex b m) :
    waiting G c (e::l) v = remains G c e v := by
  rw [waiting,remains,← Finset.sum_filter]
  simp only [pending,← Finset.sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter,List.mem_toFinset,a.visible,mem_univ,true_and]

theorem current_step (a : Suffix (e::l)) (v : Vertex b m) :
    current G c d₀ l v = current G c d₀ (e::l) v - charge G c e v := by
  have h : l.toFinsetᶜ = insert e (e::l).toFinsetᶜ := by
    ext x
    have ne := (List.nodup_cons.mp a.unique).1
    by_cases hx : x = e <;> simp [hx,ne]
  unfold current
  rw [h,Finset.sum_insert (by simp)]
  ring

theorem waiting_step (a : Suffix (e::l)) (v : Vertex b m) :
    waiting G c (e::l) v = pending G c e v + waiting G c l v := by
  rw [waiting,waiting,List.toFinset_cons,Finset.sum_insert (by simpa using (List.nodup_cons.mp a.unique).1)]

#print axioms Suffix.step
#print axioms Suffix.visible
#print axioms current_at
#print axioms waiting_at
#print axioms current_step
#print axioms waiting_step
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
