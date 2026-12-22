import HigherReconstruction.OddRoofDRCutFactor

/-! Grouping the deconcatenated terms by the first input length and
ordered input unshuffle, independently of the two output cuts. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
open Finset
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open scoped Classical
variable {n l r : ℕ}

abbrev WidthCuts (n l r : ℕ) := Σ a : Fin (n+1), Cut a.val l × Cut (n-a.val) r

def sidesAt (a : Fin (n+1)) (c : Cut a.val l) (d : Cut (n-a.val) r) : Sides n l r :=
  ⟨a.val,n-a.val,Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt),c,d⟩

def fromWidths (z : WidthCuts n l r) : Sides n l r :=
  sidesAt z.1 z.2.1 z.2.2

theorem widths_inj : Function.Injective (fromWidths (n:=n) (l:=l) (r:=r)) := by
  rintro ⟨a,c,d⟩ ⟨b,e,f⟩ h
  have q : a=b := Fin.ext (congrArg Sides.a h)
  subst b
  change sidesAt a c d = sidesAt a e f at h
  cases h
  rfl

theorem widths_surj : Function.Surjective (fromWidths (n:=n) (l:=l) (r:=r)) := by
  rintro ⟨a,b,e,c,d⟩
  have hb : b = n-a := by omega
  subst b
  exact ⟨⟨⟨a,by omega⟩,c,d⟩,rfl⟩

def widthEquiv : WidthCuts n l r ≃ Sides n l r :=
  Equiv.ofBijective fromWidths ⟨widths_inj,widths_surj⟩

def leftAt (a : Fin (n+1)) (τ : Slice.Cuts a.val (n-a.val)) (i : Fin a.val) : Fin n :=
  finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)) (τ.val (Fin.castAdd (n-a.val) i))

def rightAt (a : Fin (n+1)) (τ : Slice.Cuts a.val (n-a.val)) (i : Fin (n-a.val)) : Fin n :=
  finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)) (τ.val (Fin.natAdd a.val i))

theorem sum_width_pieces {A : Type} [AddCommMonoid A]
    (g : (s : Sides n l r) → Slice.Pieces s.a s.b → A) :
    (∑ s : Sides n l r, ∑ t : Slice.Pieces s.a s.b, g s t) =
      ∑ a : Fin (n+1), ∑ c : Cut a.val l, ∑ d : Cut (n-a.val) r,
        ∑ τ : Slice.Cuts a.val (n-a.val), ∑ π : Equiv.Perm (Fin a.val),
          ∑ σ : Equiv.Perm (Fin (n-a.val)), g (sidesAt a c d) ⟨τ,π,σ⟩ := by
  calc
    _ = ∑ z : WidthCuts n l r, ∑ t : Slice.Pieces z.1.val (n-z.1.val), g (fromWidths z) t :=
      (Equiv.sum_comp widthEquiv (fun s => ∑ t : Slice.Pieces s.a s.b, g s t)).symm
    _ = ∑ a : Fin (n+1), ∑ cd : Cut a.val l × Cut (n-a.val) r,
        ∑ t : Slice.Pieces a.val (n-a.val), g (sidesAt a cd.1 cd.2) t :=
      Fintype.sum_sigma' (fun (a : Fin (n+1)) (cd : Cut a.val l × Cut (n-a.val) r) =>
        ∑ t : Slice.Pieces a.val (n-a.val), g (sidesAt a cd.1 cd.2) t)
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type' (fun (c : Cut a.val l) (d : Cut (n-a.val) r) =>
        ∑ t : Slice.Pieces a.val (n-a.val), g (sidesAt a c d) t)]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro d _
      calc
        _ = ∑ τ : Slice.Cuts a.val (n-a.val),
            ∑ p : Equiv.Perm (Fin a.val) × Equiv.Perm (Fin (n-a.val)), g (sidesAt a c d) ⟨τ,p⟩ :=
          Fintype.sum_prod_type' (fun (τ : Slice.Cuts a.val (n-a.val))
            (p : Equiv.Perm (Fin a.val) × Equiv.Perm (Fin (n-a.val))) => g (sidesAt a c d) ⟨τ,p⟩)
        _ = _ := by
          apply sum_congr rfl
          intro τ _
          exact Fintype.sum_prod_type' (fun π σ => g (sidesAt a c d) ⟨τ,π,σ⟩)

#print axioms widthEquiv
#print axioms sum_width_pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
