import HigherReconstruction.DiagonalSelectedTwOriginalRegular
import HigherReconstruction.DiagonalSelectedTwDirect
/-! The direct primitive-corner implication over k itself. No chosen
free models over the base and no naturality of a generator replacement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Derived
open DiagonalMixed DiagonalOrdinary DiagonalEnriched DiagonalClasses
open PointRecovery PointRecovery.Morita BRTV BRTV.Hyperbolic
open FormalDiagonalHessian MvPowerSeries
open Axis.Hyper Axis.Residual Axis.Residual.Small
open scoped Classical
variable {k I : Type} [Field k] {F : P k I}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 7900
variable [Fintype I] [DecidableEq I]
    {J : Type} [Fintype J] {y w : J → I} {b : I → P k I}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [IsLocalRing R] [IsLocalRing S] {Z : Singularity k R} {W : Singularity k S}
variable [CharZero k]

/-- Remove exactly the displayed hyperbolic block. The residual series
may have an arbitrary quadratic part, and the zero degree action is
transported through actual unital dg quasi-isomorphisms. -/
theorem one_block (src : BRTVon Z) (tgt : BRTVon W)
    (co : Coordinates y w none)
    {f : P k (Rest (axes y w none))} (h : f ≠ 0)
    (d : f ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w none)))^2)
    (g : F ≠ 0) (s : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp f) (t : S ≃ₐ[k] Hyp F)
    (eq : splitF y w none f = F) :
    Nonempty (Route Z.supported W.supported) := by
  subst F
  obtain ⟨r,hr⟩ := exists_splitting f ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) d))
  have hb := raw_split (y:=y) (w:=w) (o:=none) hr
  have hr' := simple_split (y:=y) (w:=w) (o:=none) hb
  let B := block co r
  have ad : Adapted ∅ (raw y w none r) := by simp [Adapted]
  have cm := (fitted co r).modelPrimitive (by simp) ad hb
  let M := free (splitF y w none f)
  let T : M.Obj := B.primitive hb
  have wz : PointRecovery.Morita.Zigzag
      (HExt.model (Layout.simple (raw y w none r) y w none) false)
      (M.dg.atLabel T) := cm
  obtain ⟨a⟩ := src _ h d e
  have ok := a.eligible h d
  obtain ⟨l⟩ := a.full_right h d hr'
  obtain ⟨v⟩ := Assemble.assembled wz
  have pre : M.dg.Pretriangulated := Slice.pre _ _
  obtain ⟨A⟩ := Replacement.pointed (S:=Z) (M:=M) ok pre (Singularity.FullSource.closed s)
    T ((Assemble.reverse l).concat v)
  let q := (A.realizes pre ok).route
  let m : Route (M.hull T) (M.hull (point hb)) := (Route.forward (same_hull B hb)).symm
  exact ⟨q.trans (m.trans (residue tgt g s t hb).some)⟩

theorem one_pair (src : BRTVon Z) (tgt : BRTVon W)
    (h : F ≠ 0) (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp F) (t : S ≃ₐ[k] Hyp (BRTV.Hyperbolic.add F)) :
    Nonempty (Route Z.supported W.supported) :=
  one_block src tgt (standard I) (ren_nz h) (ren_sq d)
    (Hyperbolic.nz h) (Hyperbolic.square d) (e.trans (base_ring F).some) t (actual_pair F)

theorem tower (geo : GeometricAt k)
    (h : F ≠ 0) (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp F) (src : Singularity.FullSource (Fibre.ofEquiv e) Z)
    (n : ℕ) (tgt : BRTVon W) (t : S ≃ₐ[k] rings F n) :
    Nonempty (Route Z.supported W.supported) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨b,hb⟩ := exists_splitting F
      ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) d))
    obtain ⟨r⟩ := (src.through h d).on_hull (src.marks h d hb)
    exact ⟨r.symm.trans (residue tgt h d t hb).some⟩
  | succ n ih =>
    have nz := iterate_nz h n
    have sq := iterate_sq d n
    letI := quotient_local _ sq
    obtain ⟨V,u⟩ := geo _ nz sq
    obtain ⟨r⟩ := ih u AlgEquiv.refl
    obtain ⟨p⟩ := one_pair u tgt nz sq AlgEquiv.refl t
    exact ⟨r.trans p⟩

open ResidueDual.Node.Chart (Equation)
variable {I' : Type} [Fintype I'] [DecidableEq I']

/-- Theorem 2.1, direct (iii) → (i). The *one* intermediate
singularity category is used at two presentations of the same ring.
Neither the full dg support comparison, Knörrer periodicity, formal
Morse nor a contact witness between the two potentials is assumed. -/
theorem stable_supported_at (E : Equation k I R) (G : Equation k I' S)
    (geo : GeometricAt k)
    (b : Singularity.FullSource (Fibre.ofEquiv E.coords) Z)
    (c : Singularity.FullSource (Fibre.ofEquiv G.coords) W)
    (w : E.StableIsomorphism G) : Nonempty (OnPerfect W.supported Z.supported) := by
  obtain ⟨m,n,⟨a⟩⟩ := w
  have sq := iterate_sq E.sing m
  letI := quotient_local _ sq
  obtain ⟨V,u⟩ := geo _ (iterate_nz E.nz m) sq
  obtain ⟨l⟩ := tower geo E.nz E.sing E.coords b m u AlgEquiv.refl
  obtain ⟨r⟩ := tower geo G.nz G.sing G.coords c n u a
  exact ⟨intrinsicPerf _ (c.eligible G.nz G.sing),intrinsicPerf _ (b.eligible E.nz E.sing),
    r.trans l.symm⟩

theorem stable_supported (E : Equation k I R) (G : Equation k I' S)
    (geo : GeometricAt k) (src : BRTVon Z) (tgt : BRTVon W)
    (w : E.StableIsomorphism G) : Nonempty (OnPerfect W.supported Z.supported) :=
  stable_supported_at E G geo (src _ E.nz E.sing E.coords).some
    (tgt _ G.nz G.sing G.coords).some w

#print axioms one_block
#print axioms stable_supported_at
#print axioms one_pair
#print axioms tower
#print axioms stable_supported
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Derived
end

