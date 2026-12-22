import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTableEpsilon31
import HigherReconstruction.DiagonalBRTVOriginalFreeLineFactorThrough31

/-! Finite projective coherent stalks vanish in the very same canonical
full SY quotient model. The primitive comes from the actual native
perfect contraction, never from an old chosen Orlov/cokernel fixture. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u

namespace BoundedCoh
open SYStalk.StalkBounded
variable {R : Type u} [CommRing R]

theorem projectiveCoherentStalk_nativePerfect31 (P : Coh R) [Module.Projective R P.M] :
    nativePerfectK31 R (object P) := by
  apply nativePerfectK31_of_projective
  intro i
  by_cases hi : i = 0
  · subst i
    exact inferInstanceAs (Module.Projective R P.M)
  · letI : Subsingleton ((object P).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial P i hi
    refine Module.projective_def'.mpr ⟨0, ?_⟩
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

#print axioms projectiveCoherentStalk_nativePerfect31
end BoundedCoh

namespace SYStalk.OmegaCup31
open PointRecovery.Morita BoundedCoh StalkBounded CWArityRows31
open DiagonalClasses (cycles cls exacts)
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "S" => actualSYReferenceSingularity31 k (R:=R)

theorem actualSYReference_projectiveStalk_ident_zero31 (P : Coh R) [Module.Projective R P.M] :
    (S).model.dg.ident ((S).coh.atModule P) = 0 := by
  let A := object P
  let L := (actualSYTable31 k (R:=R))
  let D := L.hom A A
  let z : cycles D 0 := ⟨L.id A,L.closed A⟩
  let hCW := actualCW73FirstDerivedHomInvariant31 k (R:=R)
  let hP := projectiveCoherentStalk_nativePerfect31 P
  let ε := actualSYNativePerfectEpsilon31 k hCW A hP
  have he : D.d (-1) ε = z.val := actualSYNativePerfectEpsilon_d31 k hCW A hP
  change cls D 0 z = 0
  apply (Submodule.Quotient.mk_eq_zero (exacts D 0)).mpr
  change z.val ∈ DiagonalEnriched.boundaries D 0
  exact (DiagonalEnriched.boundary_at (D:=D) (n:=(-1:ℤ)) z.val).mpr ⟨ε,he⟩

theorem actualSYReference_factorProjective_zero31 {A B P : Coh R} [Module.Projective R P.M]
    (f : A.M →ₗ[R] P.M) (g : P.M →ₗ[R] B.M) :
    (S).coh.fromMap (M:=A) (N:=B) (g.comp f) = 0 := by
  let T := (S).model.dg
  have hf : (S).coh.fromMap (M:=A) (N:=P) f = 0 :=
    T.hzero_to_identZero31 (actualSYReference_projectiveStalk_ident_zero31 k P) _
  rw [(S).coh.mul (M:=A) (N:=P) (T:=B) f g,hf]
  exact T.comp_zero_rightH031 _

#print axioms actualSYReference_projectiveStalk_ident_zero31
#print axioms actualSYReference_factorProjective_zero31
end SYStalk.OmegaCup31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
