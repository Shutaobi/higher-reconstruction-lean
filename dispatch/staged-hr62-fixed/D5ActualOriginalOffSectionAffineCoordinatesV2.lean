import HigherReconstruction.D5GeoCompletion

/-! Original affine lifts of the exact regular pair used in
the completed Hartogs argument. In particular these opens are
not guessed coordinate opens D(Y) and D(Z) at the origin. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular Weyl
universe u
variable {K : Type u} [Field K]

def offSectionDy (c : K) : Surface c :=
  Ideal.Quotient.mk (equation c)
    (MvPolynomial.X Coord.y - MvPolynomial.C ((b1 PowerSeries.C PowerSeries.X c)^2))

def offSectionDz (c : K) : Surface c :=
  Ideal.Quotient.mk (equation c)
    (MvPolynomial.X Coord.z - MvPolynomial.C
      (b3 PowerSeries.C PowerSeries.X c * b4 PowerSeries.C PowerSeries.X c *
        b5 PowerSeries.C PowerSeries.X c))

theorem morphism_offSectionDy [CharZero K] (c : K) :
    morphism c (offSectionDy c) = Local.dy c := by
  have read1 : Section.axis (b1 PowerSeries.C PowerSeries.X c) =
      b1 MvPowerSeries.C (MvPowerSeries.X V.t) c :=
    Section.axis_root c 1 (-1) 2 3 4
  rw [offSectionDy, morphism_mk, map_sub, embed_X, embed_C, map_pow]
  change Ideal.Quotient.mk (Local.equation c)
    (MvPowerSeries.X V.y - (Section.axis (b1 PowerSeries.C PowerSeries.X c))^2) = Local.dy c
  exact congrArg (fun a : S K =>
    Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.y - a^2)) read1

theorem morphism_offSectionDz [CharZero K] (c : K) :
    morphism c (offSectionDz c) = Local.dz c := by
  have read3 : Section.axis (b3 PowerSeries.C PowerSeries.X c) =
      b3 MvPowerSeries.C (MvPowerSeries.X V.t) c :=
    Section.axis_root c 2 1 (-1) 3 4
  have read4 : Section.axis (b4 PowerSeries.C PowerSeries.X c) =
      b4 MvPowerSeries.C (MvPowerSeries.X V.t) c :=
    Section.axis_root c 3 1 (-1) 2 4
  have read5 : Section.axis (b5 PowerSeries.C PowerSeries.X c) =
      b5 MvPowerSeries.C (MvPowerSeries.X V.t) c :=
    Section.axis_root c 4 1 (-1) 2 3
  rw [offSectionDz, morphism_mk, map_sub, embed_X, embed_C, map_mul, map_mul]
  change Ideal.Quotient.mk (Local.equation c)
    (MvPowerSeries.X V.z - Section.axis (b3 PowerSeries.C PowerSeries.X c) *
      Section.axis (b4 PowerSeries.C PowerSeries.X c) * Section.axis (b5 PowerSeries.C PowerSeries.X c)) =
        Local.dz c
  change Ideal.Quotient.mk (Local.equation c)
    (MvPowerSeries.X V.z - Section.axis (b3 PowerSeries.C PowerSeries.X c) *
      Section.axis (b4 PowerSeries.C PowerSeries.X c) * Section.axis (b5 PowerSeries.C PowerSeries.X c)) =
      Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.z -
        b3 MvPowerSeries.C (MvPowerSeries.X V.t) c * b4 MvPowerSeries.C (MvPowerSeries.X V.t) c *
        b5 MvPowerSeries.C (MvPowerSeries.X V.t) c)
  rw [read3, read4, read5]

#print axioms offSectionDy
#print axioms offSectionDz
#print axioms morphism_offSectionDy
#print axioms morphism_offSectionDz
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
end
