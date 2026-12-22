import HROriginalKMNativeBaseChangeAtlasGlue
import HROriginalKMNativeGlueDescend

/-! The just-glued actual scheme has its two genuine projections, with
each local readback and the global commuting square. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
open HROriginalKMNativeGlueDescend
universe u
variable {X S A : Scheme.{u}} {C : Scheme.OpenCover.{0} X} {p : X ⟶ S} {q : A ⟶ S}
variable (D : ChartData C p q)

private theorem nativeBaseChangeOld_compat (a b : (nativeBaseChangeGlueData D).J) :
    (nativeBaseChangeGlueData D).f a b ≫ chartIntoOld D a.down =
      ((nativeBaseChangeGlueData D).t a b ≫ (nativeBaseChangeGlueData D).f b a) ≫ chartIntoOld D b.down := by
  change newPairLeft D a.down b.down ≫ chartIntoOld D a.down =
    (newPairSwap D a.down b.down ≫ newPairLeft D b.down a.down) ≫ chartIntoOld D b.down
  rw [newPairSwap_left]
  exact newPair_agrees_in_old D a.down b.down

def nativeBaseChangeToOld : nativeBaseChanged D ⟶ X :=
  nativeGlueDescend (nativeBaseChangeGlueData D) (fun a => chartIntoOld D a.down) (nativeBaseChangeOld_compat D)

theorem nativeBaseChangeToOld_reads (a : C.I₀) :
    nativeBaseChangeChartIncl D a ≫ nativeBaseChangeToOld D = D.old a ≫ C.f a :=
  nativeGlueDescend_reads (nativeBaseChangeGlueData D) (fun a => chartIntoOld D a.down)
    (nativeBaseChangeOld_compat D) ⟨a⟩

private theorem nativeBaseChangeBase_compat (a b : (nativeBaseChangeGlueData D).J) :
    (nativeBaseChangeGlueData D).f a b ≫ D.scalar a.down =
      ((nativeBaseChangeGlueData D).t a b ≫ (nativeBaseChangeGlueData D).f b a) ≫ D.scalar b.down := by
  change newPairLeft D a.down b.down ≫ D.scalar a.down =
    (newPairSwap D a.down b.down ≫ newPairLeft D b.down a.down) ≫ D.scalar b.down
  rw [newPairSwap_left]
  exact (newPairRight_scalar D a.down b.down).symm

def nativeBaseChangeToBase : nativeBaseChanged D ⟶ A :=
  nativeGlueDescend (nativeBaseChangeGlueData D) (fun a => D.scalar a.down) (nativeBaseChangeBase_compat D)

theorem nativeBaseChangeToBase_reads (a : C.I₀) :
    nativeBaseChangeChartIncl D a ≫ nativeBaseChangeToBase D = D.scalar a :=
  nativeGlueDescend_reads (nativeBaseChangeGlueData D) (fun a => D.scalar a.down)
    (nativeBaseChangeBase_compat D) ⟨a⟩

theorem nativeBaseChangeSquare :
    nativeBaseChangeToOld D ≫ p = nativeBaseChangeToBase D ≫ q := by
  apply (nativeBaseChangeOpenCover D).hom_ext
  intro a
  change nativeBaseChangeChartIncl D a ≫ (nativeBaseChangeToOld D ≫ p) =
    nativeBaseChangeChartIncl D a ≫ (nativeBaseChangeToBase D ≫ q)
  rw [← Category.assoc, ← Category.assoc, nativeBaseChangeToOld_reads,
    nativeBaseChangeToBase_reads, Category.assoc]
  exact (D.localCartesian a).w

#print axioms nativeBaseChangeToOld_reads
#print axioms nativeBaseChangeToBase_reads
#print axioms nativeBaseChangeSquare

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
