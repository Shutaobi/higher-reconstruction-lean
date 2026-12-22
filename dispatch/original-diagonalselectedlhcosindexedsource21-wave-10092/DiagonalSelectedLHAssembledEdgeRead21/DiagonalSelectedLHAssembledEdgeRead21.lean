import HigherReconstruction.KGDiff
import HigherReconstruction.DiagonalMoritaTable

/-! Read the same strict assembled edge at each degree of the actual
chosen end. No new basis, object, map, or quasi-isomorphism is chosen.
The four reads use the original grade support and literal put coordinates. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalDGA HHPrimitive
universe u v

attribute [local instance] ring alg

variable {k : Type u} [Field k]

private def assembledPieceEquiv21 (B : DiagonalDGA.Algebra.{u,u} k) (i : ℤ) :
    B.c.X i ≃ₗ[k] W B i :=
  LinearEquiv.ofBijective ((put B i).rangeRestrict) (by
    constructor
    · intro a b h
      exact put_inj B i (congrArg (fun z : W B i => z.val) h)
    · rintro ⟨_, ⟨a, ha⟩⟩
      exact ⟨a, Subtype.ext ha⟩)

variable {S : Type v} (L : Table.{u,u,v} k S) (x : S)
    {A : COS.AlgebraDG k} (f : COS.Edge A (dg (L.atLabel x)))

private def assembledEdgeIntoPiece21 (i : ℤ) :
    A.W i →ₗ[k] W (L.atLabel x) i :=
  (f.f.alg.toLinearMap.comp (A.W i).subtype).codRestrict _ (by
    intro a
    change f.f.alg a.val ∈ (dg (L.atLabel x)).W i
    exact f.f.grade a.property)

def assembledEdgeAt21 (i : ℤ) : A.W i →ₗ[k] (L.atLabel x).c.X i :=
  (assembledPieceEquiv21 (L.atLabel x) i).symm.toLinearMap.comp
    (assembledEdgeIntoPiece21 L x f i)

theorem assembledEdgeAt_put21 (i : ℤ) (a : A.W i) :
    put (L.atLabel x) i (assembledEdgeAt21 L x f i a) = f.f.alg a.val := by
  exact congrArg (fun z : W (L.atLabel x) i => z.val)
    ((assembledPieceEquiv21 (L.atLabel x) i).apply_symm_apply
      (assembledEdgeIntoPiece21 L x f i a))

theorem assembledEdgeAt_chain21 (i : ℤ) (a : A.W i) :
    assembledEdgeAt21 L x f (i+1) ⟨A.d a.val,A.valid.shift a.property⟩ =
      (L.atLabel x).c.d i (assembledEdgeAt21 L x f i a) := by
  apply put_inj (L.atLabel x) (i+1)
  calc
    put (L.atLabel x) (i+1)
        (assembledEdgeAt21 L x f (i+1) ⟨A.d a.val,A.valid.shift a.property⟩) =
      f.f.alg (A.d a.val) := assembledEdgeAt_put21 L x f _ _
    _ = d (L.atLabel x) (f.f.alg a.val) := f.f.chain a.val
    _ = d (L.atLabel x) (put (L.atLabel x) i (assembledEdgeAt21 L x f i a)) :=
      congrArg (d (L.atLabel x)) (assembledEdgeAt_put21 L x f i a).symm
    _ = _ := d_put (L.atLabel x) _

theorem assembledEdgeAt_one21 :
    assembledEdgeAt21 L x f 0 ⟨1,A.valid.unit⟩ = (L.atLabel x).u := by
  apply put_inj (L.atLabel x) 0
  rw [assembledEdgeAt_put21]
  change f.f.alg 1 = (1 : (dg (L.atLabel x)).T)
  exact map_one f.f.alg

theorem assembledEdgeAt_mul21 {p q n : ℤ} (e : p+q=n) (a : A.W p) (b : A.W q) :
    assembledEdgeAt21 L x f n ⟨a.val*b.val,e ▸ A.valid.product a.property b.property⟩ =
      (L.atLabel x).m e (assembledEdgeAt21 L x f p a) (assembledEdgeAt21 L x f q b) := by
  subst n
  apply put_inj (L.atLabel x) (p+q)
  calc
    put (L.atLabel x) (p+q)
        (assembledEdgeAt21 L x f (p+q) ⟨a.val*b.val,A.valid.product a.property b.property⟩) =
      f.f.alg (a.val*b.val) := assembledEdgeAt_put21 L x f _ _
    _ = f.f.alg a.val * f.f.alg b.val := map_mul f.f.alg _ _
    _ = put (L.atLabel x) p (assembledEdgeAt21 L x f p a) *
        put (L.atLabel x) q (assembledEdgeAt21 L x f q b) :=
      congrArg₂ (· * ·) (assembledEdgeAt_put21 L x f p a).symm
        (assembledEdgeAt_put21 L x f q b).symm
    _ = _ := put_prod (L.atLabel x) (show p+q=p+q from rfl) _ _

#print axioms assembledEdgeAt21
#print axioms assembledEdgeAt_put21
#print axioms assembledEdgeAt_chain21
#print axioms assembledEdgeAt_one21
#print axioms assembledEdgeAt_mul21
end HigherReconstruction.PointRecovery.Morita.Assemble
end
