import D5ActualCartanUniversalOrbitEndpoints

/-! The checked positive orbit values compose in their actual
parameters and commute with the actual target ring map. This only
uses the true coordinate reads of the specified Cartan quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v w
variable {K : Type u} [Field K] {A : Type v} [CommRing A] {B : Type w} [CommRing B]
variable (f : ActualCartanUniversalRing K →+* A)

theorem actualCartanUniversalOrbitValue_mul (s t : A) :
    actualCartanUniversalOrbitValue (actualCartanUniversalOrbitValue f s) t =
      actualCartanUniversalOrbitValue f (t * s) := by
  apply actualCartanUniversalPoint_ext
  · rw [actualCartanUniversalOrbitValue_read_ground, actualCartanUniversalOrbitValue_read_ground,
      actualCartanUniversalOrbitValue_read_ground]
  · funext j
    simp only [actualCartanUniversalOrbitValue_read_root, mul_assoc]
  · funext j
    simp only [actualCartanUniversalOrbitValue_read_fibre, mul_pow, mul_assoc]

theorem actualCartanUniversalOrbitValue_natural (g : A →+* B) (s : A) :
    g.comp (actualCartanUniversalOrbitValue f s) = actualCartanUniversalOrbitValue (g.comp f) (g s) := by
  apply actualCartanUniversalPoint_ext
  · apply RingHom.ext
    intro a
    change g (actualCartanUniversalPointGround (actualCartanUniversalOrbitValue f s) a) =
      actualCartanUniversalPointGround (actualCartanUniversalOrbitValue (g.comp f) (g s)) a
    exact (congrArg g (DFunLike.congr_fun (actualCartanUniversalOrbitValue_read_ground f s) a)).trans
      (DFunLike.congr_fun (actualCartanUniversalOrbitValue_read_ground (g.comp f) (g s)) a).symm
  · funext j
    change g (actualCartanUniversalPointRoots (actualCartanUniversalOrbitValue f s) j) =
      actualCartanUniversalPointRoots (actualCartanUniversalOrbitValue (g.comp f) (g s)) j
    calc
      _ = g (s * actualCartanUniversalPointRoots f j) :=
        congrArg g (actualCartanUniversalOrbitValue_read_root f s j)
      _ = g s * g (actualCartanUniversalPointRoots f j) := map_mul g _ _
      _ = _ := (actualCartanUniversalOrbitValue_read_root (g.comp f) (g s) j).symm
  · funext j
    change g (actualCartanUniversalPointFibre (actualCartanUniversalOrbitValue f s) j) =
      actualCartanUniversalPointFibre (actualCartanUniversalOrbitValue (g.comp f) (g s)) j
    calc
      _ = g (s ^ actualD5CartanFibreWeight j * actualCartanUniversalPointFibre f j) :=
        congrArg g (actualCartanUniversalOrbitValue_read_fibre f s j)
      _ = (g s) ^ actualD5CartanFibreWeight j * g (actualCartanUniversalPointFibre f j) := by
        rw [map_mul, map_pow]
      _ = _ := (actualCartanUniversalOrbitValue_read_fibre (g.comp f) (g s) j).symm

#print axioms actualCartanUniversalOrbitValue_mul
#print axioms actualCartanUniversalOrbitValue_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
