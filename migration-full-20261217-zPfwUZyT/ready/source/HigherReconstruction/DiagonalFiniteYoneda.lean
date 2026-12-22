import HigherReconstruction.DiagonalFiniteProbe

/-! # Strict enriched Yoneda on the finite probe subcategory -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
open DiagonalCurved FormalDiagonalHessian DiagonalAction
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {n q t : ℤ}
namespace FiniteProbe
variable {I : Type} (B : I → Probe A p)

variable (i : I) (M : ModuleR (family B))

def sectionAt (n : ℤ) : (M.c i).X n →ₗ[A] (maps (obj B i) M).X n where
  toFun x := ⟨fun X q t e => (M.act (X:=X) (Y:=i) n q t e.down).flip x,by
    intro X Z q r s t m a b c e g y
    subst s
    exact (act_assoc (X:=X) (Y:=Z) (Z:=i) M b e c x y g).symm⟩
  map_add' x y := by
    apply graded_ext
    intro X q t e g
    exact map_add (M.act (X:=X) (Y:=i) n q t e g) x y
  map_smul' c x := by
    apply graded_ext
    intro X q t e g
    exact map_smul (M.act (X:=X) (Y:=i) n q t e g) c x

def atIdentity : Chain (maps (obj B i) M) (M.c i) :=
  test M (M:=obj B i) (X:=i) ⟨(family B).unit i,closed_identity B i⟩

theorem section_ev (z : (maps (obj B i) M).X n) :
    sectionAt B i M n ((atIdentity B i M).app n z) = z := by
  apply graded_ext
  intro X q t e g
  exact (z.property (X:=X) (Y:=i) (zero_add q) (add_zero n) e e g ((family B).unit i)).symm

theorem ev_bijective (n : ℤ) : Function.Bijective ((atIdentity B i M).app n) :=
  ⟨Function.LeftInverse.injective (g:=sectionAt B i M n) (section_ev B i M),
    fun x => ⟨sectionAt B i M n x,M.unital i n x⟩⟩

theorem ev_quasi : Quasi (atIdentity B i M) :=
  bij_quasi _ _ (ev_bijective B i M)

theorem section_d (x : (M.c i).X n) :
    (maps (obj B i) M).d n (sectionAt B i M n x) =
      sectionAt B i M (n+1) ((M.c i).d n x) := by
  apply (ev_bijective B i M (n+1)).1
  have h (m : ℤ) (y : (M.c i).X m) :
      (atIdentity B i M).app m (sectionAt B i M m y) = y := M.unital i m y
  rw [← (atIdentity B i M).comm,h,h]

theorem obj_orthogonal : Orthogonal (Q:=family B) i (obj B i) :=
  fun J h => h.pull _ (ev_quasi B i J)

#print axioms ev_quasi
#print axioms section_d
#print axioms obj_orthogonal
end FiniteProbe
end
end HigherReconstruction.DiagonalEnriched
