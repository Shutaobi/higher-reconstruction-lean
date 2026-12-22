import HigherReconstruction.HRMarkedWalkCupTransport
import HigherReconstruction.DiagonalWalkRawLinearFaces31
import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! Only the right graph's actual supported table: a fixed cup cut is
linear in an original homogeneous letter of its suffix factor. This
is slot-linearity, not linearity in the choice of a cochain, and does
not sum the cuts or assert a product on H. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {x y z d b₀ : S.supported.Obj} {p r s n : ℤ}

private abbrev originalResidueRightCupSlotTable31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueRightCupSlotTable31 S

theorem originalResidueRightCupPiece_suffixSlotLinear31
    (f : multilinearTerms31 (D₀) r) (g : multilinearTerms31 (D₀) s)
    (v : Table.Walk (D₀) y z) (u₀ : Table.Walk (D₀) b₀ y) (w : Table.Walk (D₀) x d)
    (h : v.deg+(u₀.deg+(p-1+w.deg))+(r+s)=n) :
    ∃ E : ((D₀).hom d b₀).X p →ₗ[k] ((D₀).hom x z).X n, ∀ a,
      auditCupPiece (rawCoeff31 f.val) (rawCoeff31 g.val) v (u₀.append (.cons a w))
        (by simpa only [deg_append,deg_cons] using h) = E a := by
  let j := u₀.deg+(p-1+w.deg)+s
  have hg : Multilinear (rawCoeff31 g.val) := g.property
  obtain ⟨Q,hQ⟩ := hg (p:=p) (n:=j) u₀ w rfl
  have e : (v.deg+r)+j=n := by
    dsimp only [j]
    omega
  let P := (D₀).m (a:=x) (b:=y) (c:=z) e (rawCoeff31 f.val v rfl)
  let T := (rawTwistLM31 (k:=k) (((D₀).hom x z).X n) (s*v.deg)).comp (P.comp Q)
  refine ⟨T, ?_⟩
  intro a
  let tail := u₀.append (.cons a w)
  have ht : tail.deg+s=j := by simp only [tail,j,deg_append,deg_cons]
  have hread : rawCoeff31 g.val tail ht = Q a := hQ a
  unfold auditCupPiece
  calc
    _ = twist (s*v.deg) (P (rawCoeff31 g.val tail ht)) :=
      congrArg (twist (s*v.deg)) (mright (rawCoeff31 g.val) tail (rawCoeff31 f.val v rfl))
    _ = twist (s*v.deg) (P (Q a)) := congrArg (fun b => twist (s*v.deg) (P b)) hread
    _ = T a := (rawTwistLM31_apply (k:=k) (((D₀).hom x z).X n) (s*v.deg) (P (Q a))).symm

#print axioms originalResidueRightCupPiece_suffixSlotLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
