import HigherReconstruction.HHAngularGraphDirect
/-! Source side of Cattaneo–Felder A.8 in suspended coordinates.
We use ordered *positions*, not an unordered pair of distinct monomials:
the two values may coincide. -/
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

abbrev Ordered (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def mark (p : Ordered n) : Finset (Fin n) := {p.val.1,p.val.2}

theorem order_card (s : Finset (Fin n)) : (Probe.order s).length = s.card := by
  have e : (Probe.order s).toFinset = s := by ext i; simp [Probe.order_mem]
  rw [← List.toFinset_card_of_nodup (Probe.order_unique s),e]

theorem sublist_card (j : Fin n → Key I) (s : Finset (Fin n)) :
    (Grid.sublist j s).length = s.card := by
  rw [Grid.sublist,List.length_map,order_card]

theorem marked (p : Ordered n) : Probe.order (mark p) = [p.val.1,p.val.2] := by
  have h : p.val.1 < p.val.2 := p.property
  apply List.eq_of_perm_of_sorted (r:=fun a b => a ≤ b)
  · apply List.perm_ext_iff_of_nodup (Probe.order_unique _) (by simp [h.ne]) |>.mpr
    intro i
    simp [Probe.order_mem,mark]
  · exact (List.pairwise_le_finRange n).filter _
  · simp [h.le]

theorem mark_injective : Function.Injective (@mark n) := by
  intro x y h
  have a := (marked x).symm.trans ((congrArg Probe.order h).trans (marked y))
  simp only [List.cons.injEq,and_true] at a
  exact Subtype.ext (Prod.ext a.1 a.2)

theorem pair_positions {V : Type*} [AddCommMonoid V]
    (D : Finset (Fin n) → V) (h : ∀ s : Finset (Fin n), s.card ≠ 2 → D s = 0) :
    ∑ p : Ordered n, D (mark p) = ∑ s, D s := by
  rw [← Finset.sum_subset (s₁:=univ.filter (fun s : Finset (Fin n) => s.card = 2))
        (filter_subset _ (univ : Finset (Finset (Fin n))))
        (fun s hs hs' => h s (fun H => hs' (mem_filter.mpr ⟨hs,H⟩)))]
  apply Finset.sum_bij (fun p _ => mark p)
  · intro p _
    have hp := p.property.ne
    simp [mark,hp]
  · exact fun _ _ _ _ e => mark_injective e
  · intro s hs
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_filter.mp hs).2
    rcases lt_or_gt_of_ne ne with hij|hji
    · exact ⟨⟨(i,j),hij⟩,mem_univ _,rfl⟩
    · exact ⟨⟨(j,i),hji⟩,mem_univ _,Finset.pair_comm j i⟩
  · intros; rfl

/-- The degree in T(A)[1] = Ã[2]. -/
def susp (j : Key I) : ℤ := Grid.deg j - 1

def exponent (j : Fin n → Key I) (p : Ordered n) : ℤ :=
  (∑ t ∈ Iio p.val.1,susp (j p.val.1)*susp (j t)) +
  (∑ t ∈ Iio p.val.2,susp (j p.val.2)*susp (j t)) -
    susp (j p.val.1)*susp (j p.val.2)

theorem sign_pair (j : Fin n → Key I) (p : Ordered n) :
    Flow.koszul (fun i => Grid.atom k (j i)) (mark p) = Weight.χ k (exponent j p) := by
  let x := p.val.1
  let y := p.val.2
  have h : x < y := p.property
  have a : (mark p)ᶜ.filter (fun t => t < x) = Iio x := by
    ext t
    simp only [mark,mem_filter,mem_compl,mem_insert,mem_singleton,mem_Iio]
    change (¬(t=x ∨ t=y) ∧ t<x) ↔ t<x
    exact and_iff_right_of_imp fun ht => not_or.mpr ⟨ht.ne,(ht.trans h).ne⟩
  have b : (mark p)ᶜ.filter (fun t => t < y) = (Iio y).erase x := by
    ext t
    simp only [mark,mem_filter,mem_compl,mem_insert,mem_singleton,mem_Iio,mem_erase]
    change (¬(t=x ∨ t=y) ∧ t<y) ↔ t≠x ∧ t<y
    exact ⟨fun ht => ⟨(not_or.mp ht.1).1,ht.2⟩,
      fun ht => ⟨not_or.mpr ⟨ht.1,ht.2.ne⟩,ht.2⟩⟩
  unfold Flow.koszul
  congr 1
  change (∑ i ∈ ({x,y}:Finset _), ∑ t ∈ (mark p)ᶜ,
    if t < i then susp (j i) * susp (j t) else 0) = _
  rw [sum_pair h.ne,← sum_filter,← sum_filter,a,b,
    sum_erase_eq_sub (mem_Iio.mpr h),mul_comm (susp (j y)) (susp (j x))]
  exact (add_sub_assoc _ _ _).symm

def source (R : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) : Arrays P :=
  ∑ p : Ordered n, Weight.χ k (exponent j p) •
    (∑ t ∈ support₂ o k (j p.val.1) (j p.val.2),
        Weight.entry t (Grid.pair o k (j p.val.1) (j p.val.2)) •
          R (t::Grid.sublist j (mark p)ᶜ))

theorem source_eq (R : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) :
    source R o j = sourceBoundary R o j := by
  unfold sourceBoundary
  rw [← pair_positions]
  · apply Finset.sum_congr rfl
    intro p _
    have e : Grid.sublist j (mark p) = [j p.val.1,j p.val.2] := by
      rw [Grid.sublist,marked]; rfl
    rw [e,sign_pair,incoming]
  intro s h
  have ne : (Grid.sublist j s).length ≠ 2 := (sublist_card j s).symm ▸ h
  have z : incoming R o (Grid.sublist j s) (Grid.sublist j sᶜ) = 0 := by
    generalize Grid.sublist j s = w at *
    match w with
    | [] | [_] | _::_::_::_ => rfl
    | [_,_] => exact False.elim (ne rfl)
  rw [z,smul_zero]

#print axioms marked
#print axioms pair_positions
#print axioms sign_pair
#print axioms source_eq
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
