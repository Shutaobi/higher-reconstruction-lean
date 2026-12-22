import HigherReconstruction.DiagonalBRTVCWActualOmegaPreConeRows31

/-! For the true Ω-stage precomposition, quasi-isomorphisms on all
internal arity rows imply a quasi-isomorphism of the actual total.
At every degree its genuine cone has finite arity support; boundaries
are lifted low-to-high without assuming any uniform bound in degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
open DiagonalTower (Chain Quasi)
open DiagonalEnriched (Acyclic acyclic_cone quasi_of_acyclic)
open BoundedSingularPreStage (preChain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}
variable (f : Chain A.cochain B.cochain) (T : BoundedCoh R) (t : ℕ)
local notation "D" => ActualOmegaPreCone31 k f T t
local notation "read" => omegaPreCone_read31 k f T t

private theorem omegaPreCone_d_zero_before31 (q : ℤ) (l : ℕ) (x : (D).X q)
    (h : ∀ j ≤ l, read q j x = 0) : read (q+1) l ((D).d q x) = 0 := by
  rw [omegaPreCone_d_read_of_lower31 k f T t q l x (fun j hj => h j hj.le),
    h l (le_refl l), map_zero]

theorem omegaStagePre_quasi_of_rows31
    (h : ∀ p, Quasi (omegaRowPreChain31 k f T p t)) :
    Quasi (preChain k (A:=A) (B:=B) (C:=T) f t) := by
  apply quasi_of_acyclic
  intro q x hx
  have hRows (p : ℕ) : Acyclic (ActualOmegaRowCone31 k f T t p) :=
    acyclic_cone (omegaRowPreChain31 k f T p t) (h p)
  have clear : ∀ m : ℕ, ∃ y : (D).X q, ∀ l < m, read (q+1) l (x - (D).d q y) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨0,fun l hl => (Nat.not_lt_zero l hl).elim⟩
    | succ m prev =>
      obtain ⟨y,hy⟩ := prev
      let z := x - (D).d q y
      have hz : (D).d (q+1) z = 0 := by
        dsimp only [z]
        rw [map_sub,hx,(D).dd,sub_zero]
      have hclosed : (ActualOmegaRowCone31 k f T t m).d (q+1) (read (q+1) m z) = 0 := by
        rw [← omegaPreCone_d_read_of_lower31 k f T t (q+1) m z hy,hz,omegaPreCone_read_zero31]
      obtain ⟨a,ha⟩ := hRows m q (read (q+1) m z) hclosed
      let w := omegaPreCone_place31 k f T t q m a
      have hw : ∀ l < m, read q l w = 0 := by
        intro l hl
        exact omegaPreCone_read_other31 k f T t q a (ne_of_lt hl)
      refine ⟨y+w,?_⟩
      intro l hl
      have hcut : x-(D).d q (y+w) = z-(D).d q w := by rw [map_add,sub_add_eq_sub_sub]
      rw [hcut,omegaPreCone_read_sub31]
      by_cases he : l = m
      · subst l
        rw [omegaPreCone_d_read_of_lower31 k f T t q m w hw,
            show read q m w = a from omegaPreCone_read_same31 k f T t q m a,
            ha,sub_self]
      · have hlt : l < m := lt_of_le_of_ne (Nat.le_of_lt_succ hl) he
        have hzero := omegaPreCone_d_zero_before31 k f T t q l w
          (fun j hj => hw j (lt_of_le_of_lt hj hlt))
        exact sub_eq_zero.mpr ((hy l hlt).trans hzero.symm)
  let M := omegaPreCone_arityCeil31 A B T t (q+1)
  obtain ⟨y,hy⟩ := clear (M+1)
  have hz : x - (D).d q y = 0 := by
    apply omegaPreCone_ext_zero31 k f T t
    intro p
    by_cases hp : p < M+1
    · exact hy p hp
    · apply omegaPreCone_read_above31 k f T t
      omega
  exact ⟨y,(sub_eq_zero.mp hz).symm⟩

#print axioms omegaStagePre_quasi_of_rows31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
end
