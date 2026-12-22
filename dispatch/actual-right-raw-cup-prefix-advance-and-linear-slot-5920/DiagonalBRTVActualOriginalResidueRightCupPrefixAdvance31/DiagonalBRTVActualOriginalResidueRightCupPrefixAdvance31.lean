import HigherReconstruction.HRMarkedWalkCupTransport
import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! One native scan advance after the variable letter is already
in the prefix of the original right supported walk. The displayed
scan coefficient uses the same output degree before and after the
advance normalization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {x y z d b₀ e : S.supported.Obj} {p q r s n : ℤ}

private abbrev originalResidueRightCupAdvanceTable31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueRightCupAdvanceTable31 S

theorem originalResidueRightCupPrefix_advance31
    (v : Table.Walk (D₀) b₀ z) (u₀ : Table.Walk (D₀) y d)
    (a : ((D₀).hom d b₀).X p) (b : ((D₀).hom e y).X q) :
    (v.append (.cons a u₀)).append (.cons b (.nil e)) =
      v.append (.cons a (u₀.append (.cons b (.nil e)))) := by
  induction v with
  | nil => rfl
  | cons c v ih => rw [append_cons,append_cons,append_cons,ih]

theorem originalResidueRightCupPrefix_advanceScan31
    (f : TermsAt (D₀) r) (g : TermsAt (D₀) s)
    (v : Table.Walk (D₀) b₀ z) (u₀ : Table.Walk (D₀) y d)
    (a : ((D₀).hom d b₀).X p) (b : ((D₀).hom e y).X q) (w : Table.Walk (D₀) x e)
    (h : (v.deg+(p-1+u₀.deg))+(q-1+w.deg)+(r+s)=n) :
    auditCupScan f g ((v.append (.cons a u₀)).append (.cons b (.nil e))) w
      (by simpa only [deg_append,deg_cons,deg_nil,add_zero,add_assoc] using h) =
    auditCupScan f g (v.append (.cons a (u₀.append (.cons b (.nil e))))) w
      (by simpa only [deg_append,deg_cons,deg_nil,add_zero,add_assoc] using h) := by
  let A := (v.append (.cons a u₀)).append (.cons b (.nil e))
  let B := v.append (.cons a (u₀.append (.cons b (.nil e))))
  have hA : A.deg+w.deg+(r+s)=n := by
    simpa only [A,deg_append,deg_cons,deg_nil,add_zero,add_assoc] using h
  have he : A = B := originalResidueRightCupPrefix_advance31 S v u₀ a b
  have hB : B.deg+w.deg+(r+s)=n :=
    (congrArg (fun Z : Table.Walk (D₀) e z => Z.deg+w.deg+(r+s)) he.symm).trans hA
  have read (Z : Table.Walk (D₀) e z) (heZ : A = Z)
      (hZ : Z.deg+w.deg+(r+s)=n) :
      auditCupScan f g A w hA = auditCupScan f g Z w hZ := by
    subst Z
    rfl
  exact read B he hB

#print axioms originalResidueRightCupPrefix_advance31
#print axioms originalResidueRightCupPrefix_advanceScan31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
