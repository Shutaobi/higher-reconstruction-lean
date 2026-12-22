import HigherReconstruction.LFSection
import HigherReconstruction.LFEncode

/-! Generic packaging uses only the raw chosen section on each
homogeneous mark. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 3200
variable {k : Type} [Field k] {X Y : Live k}
open ContactDescent.Small.SplitRecord

def Up.from_rows (P : Coordinates X) (Q : Frame X)
    (s : ∀ n : ℤ, COS.H X.val n →ₗ[k] Cy X n)
    (mark : ∀ n x, (At.boundaries X.val.W X.val.d n).mkQ (s n x) = x)
    (F : Words k Q.I →ₗ[k] X.val.T)
    (empty : F (word []) = 0)
    (grade : COS.Back.Weight X.val Q.wt 1 F)
    (unit : F (word [Q.unit]) = 1)
    (strict : ∀ l, Q.unit ∈ l → 2 ≤ l.length → F (word l) = 0)
    {m : List Q.I → Letters k Q.I}
    (bar : Q.d = insertionBar Q.wt m)
    (ht : F.comp (insertionBar Q.wt m) = -(X.val.d.comp F) + DGSide.quadratic Q.wt F)
    (single : ∀ a : Q.I, ∃ (n : ℤ) (x : COS.H X.val n),
      Q.mark (Finsupp.single a 1) = DFinsupp.single n x ∧
      F (word [a]) = koszulSign k n • (s n x).val) :
    Up P Q.conjugate where
  s := s
  mark := mark
  f := P.encode F
  strict := P.encode_strict _ unit strict
  grade := P.encode_grade _ grade
  chain := by
    change (expand (P.encode F)).comp Q.d = _
    rw [bar]
    exact P.encode_chain _ empty grade ht
  read a := by
    obtain ⟨n,x,h,g⟩ := single a
    exact (congrArg P.r.symm g).trans
      ((congrArg (incl P.r) (signed_single Q s a n x h)).trans (incl_single _ _ _)).symm

#print axioms Up.from_rows
end HigherReconstruction.HHPrimitive.Anchor.Local
end
