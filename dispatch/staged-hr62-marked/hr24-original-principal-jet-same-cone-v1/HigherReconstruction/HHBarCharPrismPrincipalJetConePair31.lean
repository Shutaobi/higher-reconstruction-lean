import HigherReconstruction.HHBarCharPrismPrincipalJetMap31
import HigherReconstruction.DiagonalConeTriangle

/-! Same actual mapping-cone term, compared to the product of the two
principal quotient terms. Both formulas are read on the original pair. -/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower
universe u v

variable {R : Type u} [CommRing R] {D E : Cochain.{u,v} R} (f : Chain D E) (r : R) (n : ℤ)

theorem principalScalarConeRep_eq_iff31 (y y' : E.X n) (x x' : D.X (n + 1)) :
    principalScalarReduction31 (mappingCone f) r n (y, x) =
        principalScalarReduction31 (mappingCone f) r n (y', x') ↔
      (principalScalarReduction31 E r n y = principalScalarReduction31 E r n y') ∧
        principalScalarReduction31 D r (n + 1) x = principalScalarReduction31 D r (n + 1) x' := by
  simp only [principalScalarReduction_eq_iff_rsub31]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨a.1, congrArg (fun z : (mappingCone f).X n => z.1) ha⟩,
      ⟨a.2, congrArg (fun z : (mappingCone f).X n => z.2) ha⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), Prod.ext ha hb⟩

def principalScalarConeProjections31 :
    principalScalarTerm31 (mappingCone f) r n →ₗ[R ⧸ principalScalarIdeal31 r]
      (principalScalarTerm31 E r n × principalScalarTerm31 D r (n + 1)) :=
  (principalScalarJetTermMap31 (mappingCone f) E r n n
    (LinearMap.fst R (E.X n) (D.X (n + 1)))).prod
    (principalScalarJetTermMap31 (mappingCone f) D r n (n + 1)
      (LinearMap.snd R (E.X n) (D.X (n + 1))))

theorem principalScalarConeProjections_mk31 (y : E.X n) (x : D.X (n + 1)) :
    principalScalarConeProjections31 f r n (principalScalarReduction31 (mappingCone f) r n (y, x)) =
      (principalScalarReduction31 E r n y, principalScalarReduction31 D r (n + 1) x) := rfl

def principalScalarConePair31 :
    principalScalarTerm31 (mappingCone f) r n ≃ₗ[R ⧸ principalScalarIdeal31 r]
      (principalScalarTerm31 E r n × principalScalarTerm31 D r (n + 1)) :=
  LinearEquiv.ofBijective (principalScalarConeProjections31 f r n) (by
    constructor
    · intro z z' h
      obtain ⟨⟨y, x⟩, rfl⟩ := (principalScalarSub31 (mappingCone f) r n).mkQ_surjective z
      obtain ⟨⟨y', x'⟩, rfl⟩ := (principalScalarSub31 (mappingCone f) r n).mkQ_surjective z'
      change principalScalarConeProjections31 f r n (principalScalarReduction31 (mappingCone f) r n (y, x)) =
        principalScalarConeProjections31 f r n (principalScalarReduction31 (mappingCone f) r n (y', x')) at h
      simp only [principalScalarConeProjections_mk31] at h
      exact (principalScalarConeRep_eq_iff31 f r n y y' x x').mpr
        ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨y, x⟩
      obtain ⟨a, rfl⟩ := (principalScalarSub31 E r n).mkQ_surjective y
      obtain ⟨b, rfl⟩ := (principalScalarSub31 D r (n + 1)).mkQ_surjective x
      exact ⟨principalScalarReduction31 (mappingCone f) r n (a, b),
        principalScalarConeProjections_mk31 f r n a b⟩)

theorem principalScalarConePair_mk31 (y : E.X n) (x : D.X (n + 1)) :
    principalScalarConePair31 f r n (principalScalarReduction31 (mappingCone f) r n (y, x)) =
      (principalScalarReduction31 E r n y, principalScalarReduction31 D r (n + 1) x) :=
  principalScalarConeProjections_mk31 f r n y x

theorem principalScalarConePair_symm_mk31 (y : E.X n) (x : D.X (n + 1)) :
    (principalScalarConePair31 f r n).symm
        (principalScalarReduction31 E r n y, principalScalarReduction31 D r (n + 1) x) =
      principalScalarReduction31 (mappingCone f) r n (y, x) :=
  (congrArg (principalScalarConePair31 f r n).symm
    (principalScalarConePair_mk31 f r n y x).symm).trans
      ((principalScalarConePair31 f r n).symm_apply_apply _)

#print axioms principalScalarConeRep_eq_iff31
#print axioms principalScalarConePair_mk31
#print axioms principalScalarConePair_symm_mk31
end HigherReconstruction.DiagonalTriangle
