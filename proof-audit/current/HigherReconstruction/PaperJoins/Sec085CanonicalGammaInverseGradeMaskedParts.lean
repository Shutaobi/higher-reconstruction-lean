import HigherReconstruction.PaperJoins.Sec085OriginalSYQuotientStalkWorldFromTwoTriangulatedProperties

/- Compute the finite-map formula before reducing the concrete category
of every bounded coherent complex.  First expose the selected H-zero
inverse table at abstract Y, then compute both identities at an abstract
table, then use the checked all-grade raw read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalClasses
set_option autoImplicit false
universe u v
variable {k : Type u} [Field k] {A B : Type v}
variable {L : Table.{u,u,v} k A} {M : Table.{u,u,v} k B}

/-- Apply the inverse to the cohomology map with both dg Hom tables still
completely opaque. Its quotient modules are the canonical cycle quotients. -/
def actualTableHZeroPreimage85 (e : Table.Embedding L M) (X Y : A)
    (x : M.Hom (e.obj X) (e.obj Y) 0) : L.Hom X Y 0 := (e.mapH X Y).symm x

theorem actualTableHZeroPreimageRead85 (e : Table.Embedding L M) (X Y : A)
    (x : M.Hom (e.obj X) (e.obj Y) 0) :
    onH (e.arrow.f X Y) 0 (actualTableHZeroPreimage85 e X Y x) = x :=
  (e.mapH X Y).apply_symm_apply x

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open PointRecovery.Morita HigherReconstruction.Periodic
open SYStalk.OmegaCup31 DiagonalClasses
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
universe u v
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable (Y : Cat.World.{0,1} k)
variable (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)
variable (inc : Table.Embedding (k:=k) Y.enhancement.dg (actualSYReferenceSingularity31 k (R:=R)).model.dg)
variable (m : ∀ N : Coh R, Table.Match (actualSYReferenceSingularity31 k (R:=R)).model.dg
    (inc.obj (Γ N.M)) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N))

/-- Same statement as the actual finite map, but with the underlying
two closed endpoint actions isolated while the old Y is opaque. -/
theorem actualChosenStalkExpandedGradedMap85 (N U : Coh R) (f : N.M →ₗ[R] U.M) :
    actualChosenStalkGradedMap85 Y Γ inc m N U f =
      (Y.B.zeroClass (Γ N.M) (Γ U.M)
        (actualTableHZeroPreimage85 inc (Γ N.M) (Γ U.M)
          (onH (Table.post (inc.obj (Γ N.M)) (m U).g) 0
            (onH (Table.pre ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule U) (m N).f) 0
              ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=N) (N:=U) f))))).val := rfl

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalClasses
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
universe u v
variable {k : Type u} [Field k] {O : Type v} (L : Table.{u,u,v} k O)

theorem actualLiteralReflHZeroConjugate85 (X Y : O) (x : L.Hom X Y 0) :
    onH (Table.post X (Table.Match.refl L Y).g) 0
      (onH (Table.pre Y (Table.Match.refl L X).f) 0 x) = x := by
  rw [Table.postH,Table.preH]
  exact ((Table.unitH (L.comp (add_zero (0:ℤ)) x (L.ident X))).1).trans (Table.unitH x).2

/-- Reconstruct exactly the original homogeneous summand, with the same
two reflexive markings. No module or concrete quotient has been unfolded. -/
theorem actualOldWorldReflInverseGraded85 (X Y : O) (x : L.Hom X Y 0) :
    ((actualNativeTableOldWorld85 L).B.zeroClass X Y
      (actualTableHZeroPreimage85 (actualNativeTableOldWorldReadEmbedding85 L) X Y
        (onH (Table.post X (Table.Match.refl L Y).g) 0
          (onH (Table.pre Y (Table.Match.refl L X).f) 0 x)))).val =
        (actualNativeTestPeriodicGrade31 L X Y 0 x).val := by
  rw [actualLiteralReflHZeroConjugate85]
  let e := actualNativeTableOldWorldReadEmbedding85 L
  let z := actualTableHZeroPreimage85 e X Y x
  exact (actualNativeOldWorldGradedRead85 L X Y 0 z).trans
    (congrArg (fun a : L.Hom X Y 0 => (actualNativeTestPeriodicGrade31 L X Y 0 a).val)
      (actualTableHZeroPreimageRead85 e X Y x))

#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.actualChosenStalkExpandedGradedMap85
#print axioms actualLiteralReflHZeroConjugate85
#print axioms actualOldWorldReflInverseGraded85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
