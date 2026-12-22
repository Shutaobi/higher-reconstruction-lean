import D5ActualGlobalEndPush
import D5ActualUnitSectionReads
import D5ActualStructureModuleUnitNormalization

/-! Extend an actual global section of T along the original
projection T→O. Evaluation at the original free unit recovers that
section, so this is the genuine injective column needed by the
regular-pair comparison, not an abstract embedding of modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
private theorem nativeActualOriginalColumn_mul_comm (D : CommRingCat.{u}) (x y : D) :
    x * y = y * x :=
  @mul_comm D (inferInstanceAs (CommMagma D)) x y

variable (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules} (p : T ⟶ nativeStructureModule X)

def nativeActualOriginalGlobalSectionColumn :
    letI := nativeActualGlobalSectionBaseModule a T
    letI := nativeActualGlobalEndBaseAlgebra a T
    NativeActualGlobalSections T →ₗ[R] End T := by
  letI := nativeActualGlobalSectionBaseModule a T
  letI := nativeActualGlobalEndBaseAlgebra a T
  refine { toFun := fun x => p ≫ nativeActualUnitInclusionOfSection T x
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    apply nativeActualGlobalEnd_ext T
    intro W z
    let w : chartRing W := p.val.app (op W) z
    change (nativeActualUnitInclusionOfSection T (x+y)).val.app (op W) w =
      (nativeActualUnitInclusionOfSection T x).val.app (op W) w +
        (nativeActualUnitInclusionOfSection T y).val.app (op W) w
    simp only [nativeActualUnitInclusionOfSection_app_scalar, map_add, smul_add]
  · intro r x
    apply nativeActualGlobalEnd_ext T
    intro W z
    let w : chartRing W := p.val.app (op W) z
    let q : chartRing W := nativeActualOpenRingRestriction (⊤ : X.Opens) W le_top (a r)
    let V := nativeActualSectionsRestriction (⊤ : X.Opens) W le_top T x
    have read :
        nativeActualSectionsRestriction (⊤ : X.Opens) W le_top T (a r • x) = q • V :=
      T.val.map_smul (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op (a r) x
    change (nativeActualUnitInclusionOfSection T (a r • x)).val.app (op W) w =
      evalLinear W T (nativeActualGlobalEnd_scalar T (a r))
        ((nativeActualUnitInclusionOfSection T x).val.app (op W) w)
    rw [nativeActualGlobalEnd_scalar_reads, nativeActualUnitInclusionOfSection_app_scalar,
      nativeActualUnitInclusionOfSection_app_scalar, read]
    change w • (q • V) = q • (w • V)
    let D : CommRingCat.{u} := X.presheaf.obj (op W)
    have commute : w * q = q * w := nativeActualOriginalColumn_mul_comm D w q
    calc
      w • (q • V) = (w * q) • V := (mul_smul w q V).symm
      _ = (q * w) • V := congrArg (fun t : chartRing W => t • V) commute
      _ = q • (w • V) := mul_smul q w V

theorem nativeActualOriginalGlobalSectionColumn_reads (j : nativeStructureModule X ⟶ T)
    (split : j ≫ p = 𝟙 _) (x : NativeActualGlobalSections T) :
    nativeActualGlobalEndPush a T (nativeActualOriginalGlobalSectionColumn a p x)
      (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))) = x := by
  rw [nativeActualGlobalEndPush_apply]
  change (nativeActualUnitInclusionOfSection T x).val.app (op (⊤ : X.Opens))
    (p.val.app (op (⊤ : X.Opens)) (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))) = x
  rw [nativeStructureModule_actualSplit_unit T j p split, nativeActualUnitInclusionOfSection_reads,
    nativeActualGlobalSectionRestriction_id]

theorem nativeActualOriginalGlobalSectionColumn_injective (j : nativeStructureModule X ⟶ T)
    (split : j ≫ p = 𝟙 _) :
    Function.Injective (nativeActualOriginalGlobalSectionColumn a p) := by
  intro x y h
  let t : NativeActualGlobalSections T := j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
  exact (nativeActualOriginalGlobalSectionColumn_reads a p j split x).symm.trans
    ((congrArg (fun f : End T => nativeActualGlobalEndPush a T f t) h).trans
      (nativeActualOriginalGlobalSectionColumn_reads a p j split y))

#print axioms nativeActualOriginalGlobalSectionColumn
#print axioms nativeActualOriginalGlobalSectionColumn_reads
#print axioms nativeActualOriginalGlobalSectionColumn_injective
end HigherReconstruction.D5ActualAffine
end
