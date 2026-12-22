import HigherReconstruction.HR67SameFNativeFiniteGammaAffineCover

/-! The original Fin-numbered opens cover the same X. Reindex the
already chosen `X.affineCover.finiteSubcover` itself; no new affine
cover or surjectivity assumption is introduced. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
universe u

theorem nativeSameFFiniteAffineOpen_iSup (X : Scheme.{u}) [CompactSpace X] :
    (⨆ i, nativeSameFFiniteAffineOpen X i) = ⊤ := by
  let C := nativeSameFFiniteAffineSubcover X
  let e := nativeSameFFiniteAffineNumbering X
  let V : C.I₀ → X.Opens := fun i => (C.f i).opensRange
  have eq : (⨆ j : Fin (nativeSameFFiniteAffineSize X), V (e j)) =
      ⨆ i : C.I₀, V i := by
    apply le_antisymm
    · exact iSup_le fun j => le_iSup V (e j)
    · refine iSup_le fun i => ?_
      obtain ⟨j, hj⟩ := e.surjective i
      calc
        V i = V (e j) := congrArg V hj.symm
        _ ≤ _ := le_iSup (fun t : Fin (nativeSameFFiniteAffineSize X) => V (e t)) j
  change (⨆ j : Fin (nativeSameFFiniteAffineSize X), V (e j)) = ⊤
  exact eq.trans C.iSup_opensRange

#print axioms nativeSameFFiniteAffineOpen_iSup
end HigherReconstruction.D5ActualAffine
end
