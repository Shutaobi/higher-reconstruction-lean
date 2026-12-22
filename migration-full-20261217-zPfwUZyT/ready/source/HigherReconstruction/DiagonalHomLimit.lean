import HigherReconstruction.DiagonalHomRealization

/-!
# §2: End(Δ) → holimᵣ Hom(Δᵣ,Δ), before the dg Yoneda step

The stage is the submodule of actual S-linear maps of the required
integer degree. We identify the underlying submodule, its differential,
its transitions, and the unit separately. Thus the quasi-isomorphism
below concerns precomposition itself, not an unspecified comparison.
-/

namespace HigherReconstruction.DiagonalHom

noncomputable section
open DiagonalTower DiagonalDual DiagonalWeights DiagonalEnd
open FormalDiagonalHessian CompletedDiagonalFormal

variable {k I : Type*} [Field k] [Fintype I] (F : MvPowerSeries I (Periodic k))

abbrev homTower := Transport.tower (T := KT F) (columnsMap F) (columns_inj F)
abbrev duality : Ladder (KT F) (homTower F) :=
  Transport.ladder (T := KT F) (columnsMap F) (columns_inj F)
abbrev precompose := (unitK F).via (duality F)

theorem hom_stage (r : ℕ) (n : ℤ) (t : Maps k I) :
    columns deg (axes I) n t ↔ ∃ h : ((homTower F).stage r).X n, h.val = t := by
  rw [columns_range F r]
  exact ⟨fun h => ⟨⟨t,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩

theorem hom_d (r : ℕ) (n : ℤ) (h : ((homTower F).stage r).X n) (z : Approx k I) :
    (((homTower F).stage r).d n h).val z =
      DDelta F (h.val z) - twist n (h.val (approxD F r z)) := by
  obtain ⟨x, rfl⟩ := (Transport.iso (T := KT F) (columnsMap F) (columns_inj F) r n).surjective h
  have he := congrArg (fun t : ((homTower F).stage r).X (n+1) => t.val z)
    (((duality F).leg r).comm n x)
  exact he.trans (columns_d F r n x z)

theorem hom_transition (r : ℕ) (n : ℤ) (h : ((homTower F).stage (r+1)).X n) :
    (((homTower F).down r).app n h).val = h.val.comp (up k I) := by
  obtain ⟨x, rfl⟩ := (Transport.iso (T := KT F) (columnsMap F) (columns_inj F) (r+1) n).surjective h
  have he := congrArg (fun t : ((homTower F).stage r).X n => t.val)
    ((duality F).comm r n x)
  exact he.trans (LinearMap.ext (columns_transition F r n x))

theorem hom_unit (r : ℕ) (n : ℤ) (x : (endComplex F).X n) :
    (((precompose F).leg r).app n x).val = x.val.comp (aug k I) :=
  columns_unit F r n x

theorem duality_holim_cover : Cover (duality F).holim :=
  (duality F).holim_cover (Transport.cover _ _)

variable [DecidableEq I]

theorem precompose_holim_quasi : Quasi (precompose F).toHolim :=
  Aug.via_quasi (unitK F) (duality F) (Transport.cover _ _) (end_holim_quasi F)

#print axioms hom_stage
#print axioms hom_d
#print axioms hom_transition
#print axioms hom_unit
#print axioms duality_holim_cover
#print axioms precompose_holim_quasi

end
end HigherReconstruction.DiagonalHom

