import HigherReconstruction.DiagonalBRTVInputs

/-! The literal module augmentation is characterized before
localization. Once a chosen model supplies the genuine comparison
square, the specified degree-zero arrow (not just its endpoints) is
transported through that square. -/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {A B C A' B' : S}

local notation "μ" => L.comp (zero_add (0 : ℤ))
local notation "r₀" => (zero_add (0 : ℤ))

theorem Invertible.compose_zero {a : L.Hom A B 0} {b : L.Hom B C 0}
    (ha : L.Invertible a) (hb : L.Invertible b) :
    L.Invertible (μ b a) := by
  obtain ⟨ai,ah,ha'⟩ := ha
  obtain ⟨bi,bh,hb'⟩ := hb
  refine ⟨μ ai bi,?_ ,?_⟩
  · rw [L.reassocH r₀ r₀ r₀ r₀ ai bi (μ b a),
      ← L.reassocH r₀ r₀ r₀ r₀ bi b a, bh, (L.unitH a).1, ah]
  · rw [L.reassocH r₀ r₀ r₀ r₀ b a (μ ai bi),
      ← L.reassocH r₀ r₀ r₀ r₀ a ai bi, ha', (L.unitH bi).1, hb']

/-- This transports the actual arrow in a heterogenous H⁰ square.
The arrow on the right is neither picked nor reconstructed from an
object-wise isomorphism. -/
theorem Invertible.from_comparison_square {a : L.Hom A B 0} {b : L.Hom A' B' 0}
    (i : L.Match A A') (j : L.Match B B')
    (sq : μ (degreeZero j.f) a = μ b (degreeZero i.f))
    (ha : L.Invertible a) : L.Invertible b := by
  have h := congrArg (fun x : L.Hom A B' 0 => μ x (degreeZero i.g)) sq
  change μ (μ (degreeZero j.f) a) (degreeZero i.g) =
    μ (μ b (degreeZero i.f)) (degreeZero i.g) at h
  rw [L.reassocH r₀ r₀ r₀ r₀ (degreeZero j.f) a (degreeZero i.g),
    L.reassocH r₀ r₀ r₀ r₀ b (degreeZero i.f) (degreeZero i.g),
    i.fg, (L.unitH b).2] at h
  rw [← h]
  have hi : L.Invertible (degreeZero i.g) := ⟨degreeZero i.f,i.fg,i.gf⟩
  have hj : L.Invertible (degreeZero j.f) := ⟨degreeZero j.g,j.gf,j.fg⟩
  exact Invertible.compose_zero (Invertible.compose_zero hi ha) hj

#print axioms Invertible.compose_zero
#print axioms Invertible.from_comparison_square
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian FormalDiagonalSubstitution MvPowerSeries CompletedDiagonalSpecialization
open DiagonalMixed DiagonalOrdinary PointRecovery PointRecovery.Morita KoszulExteriorCone

universe u
variable {k I R : Type u} [Field k] [Fintype I]
    [CommRing R] [Algebra k R] [IsLocalRing R]
    {F : P k I} (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {b : I → P k I} (hb : Splits F b)

/-- Read the augmentation of PV (2.19) on a chosen module
representative, before applying any singularity quotient. -/
theorem comparison_unique
    (f : (s.cokernel (point hb)).M →ₗ[R] (Coh.residue R).M)
    (specified : ∀ x : (point hb).obj.part 0,
      f ((LinearMap.range (Fold.d₁ (point hb))).mkQ x) =
        (show (Coh.residue R).M from
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (s.π ((aug x.val) 0)))) :
    f = s.comparison h hb := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (LinearMap.range (Fold.d₁ (point hb))).mkQ_surjective z
  exact (specified x).trans ((s.comparison_mk h hb x).symm)

#print axioms comparison_unique
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
