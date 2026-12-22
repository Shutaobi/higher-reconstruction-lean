import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetZeroStalk31

/-! Any genuine acyclic strict K module belongs to the marked
replete perfect subcategory: the actual zero morphism is a quasi
onto the restriction of the original bounded zero stalk. No h₂
or first comparison equivalence is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31
open DiagonalTower (Chain Quasi)
open DiagonalEnriched (Acyclic)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

private abbrev nativeAllKoszulZeroR31 (R : Type u) [CommRing R] : BoundedCoh R :=
  SYStalk.StalkBounded.object (Projection.zeroCoherent31 R)

private theorem nativeAllKoszulZeroSubsingleton31 (i : ℤ) :
    Subsingleton ((nativeAllKoszulZeroR31 R).cochain.X i) := by
  change Subsingleton ((SYStalk.StalkComplex.single (Projection.zeroCoherent31 R)).X i)
  by_cases hi : i=0
  · subst i
    change Subsingleton (Fin 0 → R)
    exact ⟨fun _ _ => funext (fun j => Fin.elim0 j)⟩
  · exact SYStalk.StalkComplex.nonzero_degree_trivial (Projection.zeroCoherent31 R) i hi

theorem nativeAllKoszulZeroProjective31 :
    NativeBoundedProjective31 (nativeAllKoszulZeroR31 R) := by
  intro i
  let V := (nativeAllKoszulZeroR31 R).cochain.X i
  letI : Subsingleton V := nativeAllKoszulZeroSubsingleton31 (R:=R) i
  exact Module.Projective.of_split (0 : V →ₗ[R] R) (0 : R →ₗ[R] V)
    (LinearMap.ext fun _ => Subsingleton.elim _ _)

def nativeAllKoszulToZero31 (A : KoszulBounded31 F) :
    A ⟶ nativeKoszulObj31 s (nativeAllKoszulZeroR31 R) := by
  refine ⟨⟨fun _ => 0,?_⟩,?_⟩
  · intro i _
    letI : Subsingleton ((nativeKoszulObj31 s (nativeAllKoszulZeroR31 R)).base.cochain.X (i+1)) :=
      nativeAllKoszulZeroSubsingleton31 (R:=R) (i+1)
    exact Subsingleton.elim _ _
  · intro i _
    letI : Subsingleton ((nativeKoszulObj31 s (nativeAllKoszulZeroR31 R)).base.cochain.X (target i (-1))) :=
      nativeAllKoszulZeroSubsingleton31 (R:=R) (target i (-1))
    exact Subsingleton.elim _ _

theorem nativeAllKoszulToZero_quasi31 (A : KoszulBounded31 F) (hA : Acyclic A.base.cochain) :
    quasi31 F (nativeAllKoszulToZero31 s A) := by
  constructor
  · intro n x _
    letI : Subsingleton ((nativeKoszulObj31 s (nativeAllKoszulZeroR31 R)).base.cochain.X (n+1)) :=
      nativeAllKoszulZeroSubsingleton31 (R:=R) (n+1)
    exact ⟨0,map_zero _,0,Subsingleton.elim _ _⟩
  · intro n x hx _
    exact hA n x hx

theorem nativeAllKoszulPerfectLabel_of_acyclic31 (A : KoszulBounded31 F)
    (hA : Acyclic A.base.cochain) : nativeAllKoszulPerfectLabel31 s A := by
  let f := nativeAllKoszulToZero31 s A
  letI : IsIso ((q31 F).map f) := q31_inverts f (nativeAllKoszulToZero_quasi31 s A hA)
  exact (nativeAllKoszulPerfectLabel_iso31 s (asIso ((q31 F).map f))).mpr
    (nativeAllKoszulPerfectLabel_of_restriction31 s _
      (nativePerfectK31_of_projective (nativeAllKoszulZeroProjective31 (R:=R))))

#print axioms nativeAllKoszulZeroProjective31
#print axioms nativeAllKoszulToZero31
#print axioms nativeAllKoszulToZero_quasi31
#print axioms nativeAllKoszulPerfectLabel_of_acyclic31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
