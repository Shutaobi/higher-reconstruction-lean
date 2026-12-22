import HigherReconstruction.DiagonalSelectedTwFlowApplication
import HigherReconstruction.DiagonalSelectedTwMeasuredModel
/-! The cycle on the two given ordinary enhancements: on the
comparison side only free matrix factorizations and the original
transported columns, with no new hypersurface comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport
open PointRecovery PointRecovery.Morita BRTV
open HHPrimitive
open ResidueDual.Node.Chart (Equation Morse)
open PrimeGrowth.Hypersurface
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 9900


variable (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (src : Singularity.Comparison (E.split M) (E.chart M) Z)
    (tgt : Singularity.Comparison (F.split M) (F.chart M) W)
    (main : Singularity.FullSource (Fibre.ofEquiv E.coords) Z)
    (other : Singularity.FullSource (Fibre.ofEquiv F.coords) W)
    (roots : Block.RootCondition k)
    (d : Data E F M Z h l K)


include src tgt main other d roots in
theorem cycle (geo : GeometricAt k)
    (kn : Hyperbolic.Periodicity k) (s : Representatives Z) (t : Representatives W) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.LowerOnly F
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ → c₂) ∧ (c₂ → c₃) ∧ (c₃ → c₁) ∧ (c₃ → c₄) ∧ (c₄ → c₁) := by
  exact ⟨fun p => from_comparisons E F M d src tgt p.some,
    fun q => E.lower F M (E.exact_minimal F M roots q),
    fun x => Direct.Derived.stable_supported_at E F geo main other (E.lower_stable F x),
    fun x => stable_full E F geo kn main other (E.lower_stable F x),
    fun p => full_supported main other E.nz E.sing F.nz F.sing s t p.some⟩

include src tgt main other d roots in
theorem cycle_at (geo : GeometricAt k)
    (kn : Hyperbolic.Periodicity k) (s : Representatives Z) (t : Representatives W)
    {m n : ℕ} (l' : Dimension R m) (r' : Dimension S n) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.AtDimensions F m n
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₁ → E.MinimalContact F M) ∧
      (m=n → (c₁ ↔ Nonempty (R ≃ₐ[k] S)) ∧ (c₄ ↔ Contact E.F F.F)) := by
  obtain ⟨a,b,c,j,r⟩ := cycle E F M src tgt main other roots d geo kn s t
  have w := E.at_dimensions F l' r'
  have back : Nonempty (R ≃ₐ[k] S) → Nonempty (OnPerfect W.supported Z.supported) := by
    rintro ⟨e⟩
    exact c ⟨0,0,Or.inl rfl,by intro h; omega,by intro h; omega,
      ⟨(E.coords.symm.trans e).trans F.coords⟩⟩
  have h := fun z => E.exact_minimal F M roots (a z)
  refine ⟨⟨a,fun z => c (b z)⟩,⟨fun z => w.mp (b z),fun z => a (c (w.mpr z))⟩,
    ⟨fun z => j (w.mpr z),fun z => w.mp (b (a (r z)))⟩,
    ⟨r,fun z => j (b (a z))⟩,h,?_⟩
  intro eq
  subst n
  have fixed := fun z => E.equal_dimension F M l' r' (h z)
  refine ⟨⟨fun z => (fixed z).2.2,back⟩,⟨fun z => (fixed (r z)).2.1,?_⟩⟩
  intro y
  exact j ⟨0,0,Or.inl rfl,by intro g; omega,by intro g; omega,y.quotient⟩

section Measured
variable {E : Equation k I R} {F : Equation k J S} {m n : ℕ}
theorem on_models (a : Derived.MeasuredModel E m) (b : Derived.MeasuredModel F n)
    (M : Morse k) (src : a.p.Normalization M) (tgt : b.p.Normalization M)
    (pv : Koszul (Fibre.ofEquiv E.coords) a.p.singular)
    (qv : Koszul (Fibre.ofEquiv F.coords) b.p.singular)
    (roots : Block.RootCondition k) (d : Data E F M a.p.singular h l K)
    (geo : GeometricAt k) (kn : Hyperbolic.Periodicity k) :
    let Z := a.p.singular
    let W := b.p.singular
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.AtDimensions F m n
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₁ → E.MinimalContact F M) ∧
      (m=n → (c₁ ↔ Nonempty (R ≃ₐ[k] S)) ∧ (c₄ ↔ Contact E.F F.F)) :=
  cycle_at E F M (a.p.adjusted_source M src) (b.p.adjusted_source M tgt)
    (a.p.full_source pv) (b.p.full_source qv) roots d geo kn
    (a.reps src.cones) (b.reps tgt.cones) a.dimension b.dimension


#print axioms on_models
end Measured

#print axioms cycle
#print axioms cycle_at
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport
end
