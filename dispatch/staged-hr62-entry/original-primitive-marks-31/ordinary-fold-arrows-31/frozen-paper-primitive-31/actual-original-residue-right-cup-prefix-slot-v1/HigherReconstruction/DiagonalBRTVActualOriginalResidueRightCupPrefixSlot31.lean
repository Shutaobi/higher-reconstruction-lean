import HigherReconstruction.HRMarkedWalkCupTransport
import HigherReconstruction.DiagonalWalkRawLinearFaces31
import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! On the actual right supported table, a fixed cup cut is linear in
one original homogeneous letter of its prefix factor. Its suffix and
the sign from the suspended prefix degree stay fixed. No scan
closure or cohomology cup is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {x y z d b₀ : S.supported.Obj} {p r s n : ℤ}

private abbrev originalResidueRightCupPrefixSlotTable31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueRightCupPrefixSlotTable31 S

theorem originalResidueRightCupPiece_prefixSlotLinear31
    (f : multilinearTerms31 (D₀) r) (g : multilinearTerms31 (D₀) s)
    (v : Table.Walk (D₀) b₀ z) (u₀ : Table.Walk (D₀) y d) (w : Table.Walk (D₀) x y)
    (h : (v.deg+(p-1+u₀.deg))+w.deg+(r+s)=n) :
    ∃ E : ((D₀).hom d b₀).X p →ₗ[k] ((D₀).hom x z).X n,
      ∀ a : ((D₀).hom d b₀).X p,
        auditCupPiece (rawCoeff31 f.val) (rawCoeff31 g.val) (v.append (.cons a u₀)) w
          (by simpa only [deg_append,deg_cons] using h) = E a := by
  let i : ℤ := v.deg+(p-1+u₀.deg)
  have hf : Multilinear (rawCoeff31 f.val) := f.property
  obtain ⟨Q,hQ⟩ := hf (p:=p) (n:=i+r) v u₀ rfl
  have e : (i+r)+(w.deg+s)=n := by
    dsimp only [i]
    omega
  let b : ((D₀).hom x y).X (w.deg+s) := rawCoeff31 g.val w rfl
  let P : ((D₀).hom y z).X (i+r) →ₗ[k] ((D₀).hom x z).X n :=
    ((D₀).m (a:=x) (b:=y) (c:=z) e).flip b
  let T : ((D₀).hom d b₀).X p →ₗ[k] ((D₀).hom x z).X n :=
    (rawTwistLM31 (k:=k) (((D₀).hom x z).X n) (s*i)).comp (P.comp Q)
  refine ⟨T, ?_⟩
  intro a
  let pre := v.append (.cons a u₀)
  have hi : pre.deg=i := by simp only [pre,i,deg_append,deg_cons]
  have hj : pre.deg+r=i+r := congrArg (fun q : ℤ => q+r) hi
  have ec : (pre.deg+r)+(w.deg+s)=n :=
    (congrArg (fun q : ℤ => q+(w.deg+s)) hj).trans e
  have hread : rawCoeff31 f.val pre hj = Q a := hQ a
  unfold auditCupPiece
  calc
    _ = twist (s*pre.deg) (P (rawCoeff31 f.val pre hj)) :=
      congrArg (twist (s*pre.deg))
        (mleft (rawCoeff31 f.val) pre b (e:=rfl) (e':=hj) (w:=ec) (w':=e))
    _ = twist (s*i) (P (rawCoeff31 f.val pre hj)) :=
      congrArg (fun q : ℤ => twist (s*q) (P (rawCoeff31 f.val pre hj))) hi
    _ = twist (s*i) (P (Q a)) := congrArg (fun c => twist (s*i) (P c)) hread
    _ = T a := (rawTwistLM31_apply (k:=k) (((D₀).hom x z).X n) (s*i) (P (Q a))).symm

#print axioms originalResidueRightCupPiece_prefixSlotLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
