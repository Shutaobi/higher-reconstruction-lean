import HigherReconstruction.DiagonalSelectedTwDirect

/-! Literal support detection with no separate assumptions on the
stable identity, nonfreeness, or the scalar action of R/m on the
marked object. Even the comparison for stable Hom is only required
to identify the underlying k-vector spaces, not the identity maps. -/
noncomputable section
namespace HigherReconstruction.Periodic.Support.Cover
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (c : Cover R M)

/-- Any nonzero stable endomorphism forces the same free cover's
identity class to be nonzero. -/
theorem identity_from_element (x : c.stable) (hx : x ≠ 0) : c.identity ≠ 0 := by
  intro h
  have q : (1:R) ∈ (⊤ : Submodule R c.stable).annihilator :=
    (c.identity_iff 1).mp (by rw [one_smul,h])
  rw [Submodule.mem_annihilator] at q
  exact hx ((one_smul R x).symm.trans (q x Submodule.mem_top))

theorem closed_from_identity [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (h : c.identity ≠ 0) : IsLocalRing.maximalIdeal R ∈ nonfree R M := by
  rw [← stable_locus c]
  refine ⟨inferInstance,IsLocalRing.le_maximalIdeal ?_⟩
  intro e
  have a : (1:R) ∈ (⊤ : Submodule R c.stable).annihilator := by rw [e]; exact Submodule.mem_top
  exact h ((one_smul R c.identity).symm.trans ((c.identity_iff 1).mpr a))

#print axioms identity_from_element
#print axioms closed_from_identity
end HigherReconstruction.Periodic.Support.Cover
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita BRTV BRTV.Hyperbolic
open HigherReconstruction.Periodic (Cat)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7900
variable {k I R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [IsLocalRing R] [IsLocalRing S] {F : P k I}
  {Z : Singularity k R} {W : Singularity k S}

/-- The enhancement, its MCM representatives, the degree-zero
stable-Hom theorem, and Takahashi's order theorem. No hypothesis on
the support or nonvanishing of the stable residue identity. -/
structure Representatives (Z : Singularity k R) where
  O : Type 1
  L : Cat.{0} O
  [enriched : Cat.Enriched k L]
  z : Cat.DG k L
  x : O
  rep : Cat.Rep k R O
  at_point : Presentation Z z x
  sign : z.ConeConvention
  stable : rep.StableEnd L
  order : rep.Takahashi L

namespace Representatives
attribute [local instance] Representatives.enriched
variable (m : Representatives Z) {s : Fibre k R F}
  (a : Singularity.FullSource s Z) (h : F ≠ 0) (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
  {b : I → P k I} (hb : Splits F b)
include m a h d hb

/-- Transfer the nonzero class of the *actual* Koszul point through
PV, the presentation, the dg grading, and stable Hom. The final element
need not be the stable identity; the annihilator calculation above
handles that distinction. -/
theorem identity_alive : (m.rep.freeCover m.x).identity ≠ 0 := by
  have q : Z.model.dg.ident Z.residue ≠ 0 := a.alive h d hb
  have z := (m.at_point.identify.unit_alive m.at_point.residue).mpr q
  let e := (m.z.gradeClass m.x m.x 0).trans (m.stable m.x)
  exact (m.rep.freeCover m.x).identity_from_element
    (e (m.z.chain.table.ident m.x)) (fun eq => z (e.injective (eq.trans (map_zero e).symm)))

/-- The upper bound on support comes from the finite degree-zero
piece of the same point algebra, not from an assumed map out of R/m. -/
theorem marked_finite : m.L.FiniteEnd k m.x := by
  have q : FiniteDimensional k (Z.model.dg.Hom Z.residue Z.residue 0) := a.finite_mark h d hb 0
  exact (Route.fin_obj m.z.world m.x).mpr
    ((m.at_point.identify.fin m.at_point.residue 0).mpr q)

theorem marked_support : m.rep.nf m.x = {IsLocalRing.maximalIdeal R} := by
  letI := s.noetherian
  letI := s.residue_finite d
  apply Set.Subset.antisymm
  · exact (Cat.Rep.finite_support m.stable m.x).mp (m.marked_finite a h d hb)
  · exact Set.singleton_subset_iff.mpr ((m.rep.freeCover m.x).closed_from_identity
      (m.identity_alive a h d hb))

theorem test : AtClosedPoint Z := by
  letI := s.noetherian
  letI := s.residue_finite d
  intro y
  obtain ⟨u,hu⟩ := m.at_point.identify.total.2 y
  refine (m.at_point.identify.hull_iff m.at_point.residue hu).symm.trans ?_
  refine (m.sign.hull_iff m.x u).trans ?_
  rw [m.order,m.marked_support a h d hb,← Cat.Rep.finite_support m.stable u]
  exact (Route.fin_obj m.z.world u).trans (m.at_point.identify.fin hu 0)

#print axioms identity_alive
#print axioms marked_finite
#print axioms marked_support
#print axioms test
end Representatives

variable {I' : Type} [Fintype I'] [DecidableEq I'] {G : P k I'}
  {s : Fibre k R F} {t : Fibre k S G}

/-- Direct (iv) → (i), for these *two* presentations. No coordinate
normalization or comparison at any other presentation is needed. -/
theorem full_supported (a : Singularity.FullSource s Z) (c : Singularity.FullSource t W)
    (h : F ≠ 0) (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (g : G ≠ 0) (u : G ∈ IsLocalRing.maximalIdeal (P k I')^2)
    (l : Representatives Z) (r : Representatives W) (p : OnPerfect W.model Z.model) :
    Nonempty (OnPerfect W.supported Z.supported) := by
  obtain ⟨b,hb⟩ := exists_splitting F ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) d))
  obtain ⟨b',hb'⟩ := exists_splitting G ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) u))
  let e := p.descend (singular_ready g u c.orlov) (singular_ready h d a.orlov)
  obtain ⟨q⟩ := on_hulls (r.test c g u hb') (l.test a h d hb) e
  exact ⟨intrinsicPerf _ (c.eligible g u),intrinsicPerf _ (a.eligible h d),q⟩

open ResidueDual.Node.Chart (Equation)

/-- Direct (iii) → (iv), taking a common quotient presentation
before any splitting. Knörrer is used only on H⁰, at its exact
nonzero power-series input at each level. -/
theorem stable_full (E : Equation k I R) (H : Equation k I' S)
    (geo : GeometricAt k) (kn : Periodicity k)
    (a : Singularity.FullSource (Fibre.ofEquiv E.coords) Z)
    (c : Singularity.FullSource (Fibre.ofEquiv H.coords) W)
    (w : E.StableIsomorphism H) : Nonempty (OnPerfect W.model Z.model) := by
  obtain ⟨m,n,⟨e⟩⟩ := w
  have sq := iterate_sq E.sing m
  letI := quotient_local _ sq
  obtain ⟨V,u⟩ := geo _ (iterate_nz E.nz m) sq
  have common : Hyperbolic.Common (F:=E.F) (G:=H.F) (m:=m) (n:=n) e :=
    ⟨V,(u _ (iterate_nz E.nz m) sq AlgEquiv.refl).some.orlov,
      (u _ (iterate_nz H.nz n) (iterate_sq H.sing n) e).some.orlov⟩
  let r := compare_full kn E.nz H.nz E.sing H.sing common a.orlov c.orlov
  exact ⟨intrinsicPerf _ (singular_ready H.nz H.sing c.orlov),
    intrinsicPerf _ (singular_ready E.nz E.sing a.orlov),r.symm⟩

#print axioms stable_full
#print axioms full_supported
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
end

