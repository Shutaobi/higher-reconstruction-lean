import D5ActualWholeCentralOriginalCartan
import HigherReconstruction.D5GeoDimensionRoot

/-! Read the fixed affine D5 moment parameters from the original
marked Cartan coordinates, with the extending coefficient defined by
the highest root, before and after the actual marked disk and t=0
maps. The CBH existence/presentation input is not asserted here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u v
variable {R : Type u} [CommRing R]

def actualD5AffineMoment (b : Weyl.Vec R) : Option (Fin 5) → R
  | none => -(b 0 + b 1)
  | some a => Weyl.momentE b a

theorem actualD5AffineMoment_map {S : Type v} [CommRing S] (f : R →+* S) (b : Weyl.Vec R) (a : Option (Fin 5)) :
    f (actualD5AffineMoment b a) = actualD5AffineMoment (f ∘ b) a := by
  cases a with
  | none => simp only [actualD5AffineMoment, map_neg, map_add, Function.comp_apply]
  | some j => exact congrFun (Weyl.map_moment f b) j

theorem actualD5AffineMoment_weightedTrace {F : Type u} [Field F] (b : Weyl.Vec F) :
    actualD5AffineMoment b none + Simples.momentDot b Simples.θ = 0 := by
  rw [Simples.moment_orthogonal, Simples.θ_orthogonal, Simples.euclidean_plus]
  exact neg_add_cancel _

variable (K : Type u) [Field K]

def originalKMExtendedMoment (a : Option (Fin 5)) : OriginalParameters K :=
  actualD5AffineMoment (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) a

variable {K}

theorem originalKMExtendedMoment_reads_disk (c : K) (a : Option (Fin 5)) :
    parameter c (originalKMExtendedMoment K a) = actualD5AffineMoment (diskArc c) a := by
  have hb : parameter c ∘ (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) = diskArc c :=
    funext (parameter_X c)
  simpa only [originalKMExtendedMoment, hb] using
    (actualD5AffineMoment_map (parameter c) (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) a)

variable [CharZero K]

theorem originalKMExtendedMoment_reads_wholeCentral (c i : K) (hi : i ^ 2 = -1) (a : Option (Fin 5)) :
    originalWireToWholeCentral c i hi (originalBToSurface K (originalKMExtendedMoment K a)) = 0 := by
  let f := (originalWireToWholeCentral c i hi).comp (originalBToSurface K)
  have hb : f ∘ (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) = (fun _ => 0) :=
    funext (originalWireToWholeCentral_reads_b c i hi)
  change f (actualD5AffineMoment (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) a) = 0
  rw [actualD5AffineMoment_map, hb]
  cases a with
  | none => simp [actualD5AffineMoment]
  | some j => fin_cases j <;> simp [actualD5AffineMoment, Weyl.momentE]

#print axioms actualD5AffineMoment_map
#print axioms actualD5AffineMoment_weightedTrace
#print axioms originalKMExtendedMoment_reads_disk
#print axioms originalKMExtendedMoment_reads_wholeCentral
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
