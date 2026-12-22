import HigherReconstruction.DiagonalHolim

/-!
# The separate-coordinate quotient complex tower for §2
-/

namespace HigherReconstruction.DiagonalTower
noncomputable section
open DiagonalPowerBoxes
universe u u' v w

structure Based {Λ : Type u} [CommRing Λ] (E : Cochain.{u,v} Λ) where
  idx : ℤ → Type w
  [finite : ∀ n, Fintype (idx n)]
  basis : ∀ n, Module.Basis (idx n) Λ (E.X n)

attribute [instance] Based.finite

variable {A : Type u} {J : Type u'} [CommRing A] (E : Cochain.{max u u',v} (R A J))

abbrev idealPiece (s : Finset J) (r : ℕ) (n : ℤ) := cut A (E.X n) s r

def reduced (s : Finset J) (r : ℕ) : Cochain.{max u u',v} (R A J) where
  X n := E.X n ⧸ idealPiece E s r n
  d n := (idealPiece E s r n).mapQ (idealPiece E s r (n+1)) (E.d n)
    (fun _ hx => cut_map _ _ _ hx)
  dd n z := by
    obtain ⟨x, rfl⟩ := (idealPiece E s r n).mkQ_surjective z
    change (idealPiece E s r (n+1+1)).mkQ (E.d (n+1) (E.d n x)) = 0
    rw [E.dd, map_zero]

def reduce (s : Finset J) (r : ℕ) : Chain E (reduced E s r) where
  app n := (idealPiece E s r n).mkQ
  comm _ _ := rfl

theorem reduce_surj (s : Finset J) (r : ℕ) (n : ℤ) :
    Function.Surjective ((reduce E s r).app n) :=
  (idealPiece E s r n).mkQ_surjective

theorem reduce_zero (s : Finset J) (r : ℕ) (n : ℤ) (x : E.X n) :
    (reduce E s r).app n x = 0 ↔ x ∈ idealPiece E s r n :=
  Submodule.Quotient.mk_eq_zero _

theorem reduce_eq (s : Finset J) (r : ℕ) (n : ℤ) (x y : E.X n) :
    (reduce E s r).app n x = (reduce E s r).app n y ↔ x-y ∈ idealPiece E s r n :=
  Submodule.Quotient.eq _

def lower (s : Finset J) (r : ℕ) : Chain (reduced E s (r+1)) (reduced E s r) where
  app n := (idealPiece E s (r+1) n).mapQ (idealPiece E s r n) (LinearMap.id)
    (fun _ hx => cut_descending s (Nat.le_succ r) hx)
  comm n x := by
    obtain ⟨y, rfl⟩ := reduce_surj E s (r+1) n x
    rfl

theorem lower_reduce (s : Finset J) (r : ℕ) (n : ℤ) (x : E.X n) :
    (lower E s r).app n ((reduce E s (r+1)).app n x) = (reduce E s r).app n x := rfl

theorem lower_surj (s : Finset J) (r : ℕ) (n : ℤ) :
    Function.Surjective ((lower E s r).app n) := by
  intro y
  obtain ⟨x, rfl⟩ := reduce_surj E s r n y
  exact ⟨(reduce E s (r+1)).app n x, rfl⟩

def quotients (s : Finset J) : Tower.{max u u',v} (R A J) where
  stage := reduced E s
  down := lower E s

def reductions (s : Finset J) : Aug E (quotients E s) where
  leg := reduce E s
  compatible := lower_reduce E s

theorem quotients_oneSub_surj (s : Finset J) (n : ℤ) :
    Function.Surjective ((quotients E s).oneSub.app n) :=
  Tower.oneSub_surjective _ _ (fun r => lower_surj E s r n)

variable [Fintype J] (b : Based.{max u u',v,w} E)
include b

theorem reductions_injective (n : ℤ) :
    Function.Injective ((reductions E Finset.univ).product.app n) := by
  intro x y h
  apply sub_eq_zero.mp
  apply cut_separated (b.basis n)
  intro r
  exact (reduce_eq _ _ _ _ _ _).mp (congrFun h r)

theorem reductions_glue (n : ℤ) (x : ∀ r, (reduced E Finset.univ r).X n)
    (hx : (quotients E Finset.univ).oneSub.app n x = 0) :
    ∃ y, (reductions E Finset.univ).product.app n y = x := by
  choose z hz using fun r => reduce_surj E Finset.univ r n (x r)
  have compat (r : ℕ) : z (r+1) - z r ∈ idealPiece E Finset.univ r n := by
    have h : x r - (lower E Finset.univ r).app n (x (r+1)) = 0 := congrFun hx r
    rw [sub_eq_zero, ← hz (r+1), lower_reduce, ← hz r] at h
    exact (reduce_eq _ _ _ _ _ _).mp h.symm
  obtain ⟨y, hy⟩ := cut_glue (b.basis n) z compat
  exact ⟨y, funext fun r => ((reduce_eq _ _ _ _ _ _).mpr (hy r)).trans (hz r)⟩

theorem reductions_quasi : Quasi (reductions E Finset.univ).toHolim :=
  intoFiber_quasi _ _ _ (reductions_injective E b) (reductions_glue E b)
    (quotients_oneSub_surj E Finset.univ)

#print axioms lower_surj
#print axioms quotients_oneSub_surj
#print axioms reductions_glue
#print axioms reductions_quasi

end
end HigherReconstruction.DiagonalTower

