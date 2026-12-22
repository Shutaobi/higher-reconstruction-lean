import HigherReconstruction.DiagonalBRTVActualOriginalResidueRightCupPrefixAdvance31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueRightCupPrefixSlot31

/-! Linearity in one original homogeneous letter already in the
prefix of the right cup scan. The existing scan contributes its
single nil cut, or the current cons cut plus the advanced scan.
There is no new cut list or change to the remaining right word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {x y z d b₀ : S.supported.Obj} {p r s n : ℤ}

private abbrev originalResidueRightCupPrefixScanTable31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueRightCupPrefixScanTable31 S

theorem originalResidueRightCupScan_prefixSlotLinear31
    (f : multilinearTerms31 (D₀) r) (g : multilinearTerms31 (D₀) s)
    (v : Table.Walk (D₀) b₀ z) (u₀ : Table.Walk (D₀) y d) (w : Table.Walk (D₀) x y)
    (h : (v.deg+(p-1+u₀.deg))+w.deg+(r+s)=n) :
    ∃ E : ((D₀).hom d b₀).X p →ₗ[k] ((D₀).hom x z).X n,
      ∀ a : ((D₀).hom d b₀).X p,
        auditCupScan (n:=n) (rawCoeff31 f.val) (rawCoeff31 g.val) (v.append (.cons a u₀)) w
          (by simpa only [deg_append,deg_cons] using h) = E a := by
  revert u₀
  induction w with
  | nil =>
    intro u₀ h
    obtain ⟨E,hE⟩ := originalResidueRightCupPiece_prefixSlotLinear31 S f g v u₀
      (Table.Walk.nil (L:=(D₀)) x) h
    exact ⟨E, fun a => hE a⟩
  | @cons e y q b w ih =>
    intro u₀ h
    let one : Table.Walk (D₀) e y := .cons b (Table.Walk.nil (L:=(D₀)) e)
    let u₁ := u₀.append one
    have h₀ : (v.deg+(p-1+u₀.deg))+(q-1+w.deg)+(r+s)=n := by
      simpa only [deg_cons] using h
    have h₁ : (v.deg+(p-1+u₁.deg))+w.deg+(r+s)=n := by
      simpa only [u₁,one,deg_append,deg_cons,deg_nil,add_zero,add_assoc] using h₀
    obtain ⟨A,hA⟩ := originalResidueRightCupPiece_prefixSlotLinear31 S f g v u₀
      (.cons b w) h
    obtain ⟨B,hB⟩ := ih u₁ h₁
    refine ⟨A+B, ?_⟩
    intro a
    let P : Table.Walk (D₀) y z := v.append (.cons a u₀)
    let Q : Table.Walk (D₀) e z := P.append one
    let W : Table.Walk (D₀) x y := .cons b w
    have hP : P.deg+W.deg+(r+s)=n := by
      simpa only [P,W,deg_append,deg_cons] using h₀
    have hQ : Q.deg+w.deg+(r+s)=n := by
      simpa only [Q,P,one,deg_append,deg_cons,deg_nil,add_zero,add_assoc] using h₀
    have hHere : auditCupPiece (rawCoeff31 f.val) (rawCoeff31 g.val) P W hP = A a := hA a
    have hTail : auditCupScan (rawCoeff31 f.val) (rawCoeff31 g.val) Q w hQ = B a :=
      (originalResidueRightCupPrefix_advanceScan31 S (n:=n)
        (rawCoeff31 f.val) (rawCoeff31 g.val) v u₀ a b w h₀).trans (hB a)
    change auditCupPiece (rawCoeff31 f.val) (rawCoeff31 g.val) P W hP +
      auditCupScan (rawCoeff31 f.val) (rawCoeff31 g.val) Q w hQ = (A+B) a
    exact (congrArg₂ (fun I J : ((D₀).hom x z).X n => I+J) hHere hTail).trans
      (LinearMap.add_apply A B a).symm

#print axioms originalResidueRightCupScan_prefixSlotLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
