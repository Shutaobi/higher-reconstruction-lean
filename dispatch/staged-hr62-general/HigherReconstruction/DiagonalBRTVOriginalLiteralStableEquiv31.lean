import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31

/-! The H⁰ Hom of the actual literal table is explicitly equivalent to
the original ordinary cokernel Hom modulo finite-projective factors.
This construction is limited to the given literal cokernel objects. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (pick cls_pick)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev stableHomTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => stableHomTable31 F

def originalCokerFactorMap31 (Q T : Z2.Label F) :
    ((literalOddFibreCoh31 s Q).M →ₗ[R] (s.entryCok T.down).M) →ₗ[R]
      ((s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) where
  toFun g := g.comp (literalCokerToOddFibre31 s Q)
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

abbrev originalStableCokerIdeal31 (Q T : Z2.Label F) := LinearMap.range (originalCokerFactorMap31 s Q T)

abbrev originalStableCokerHom31 (Q T : Z2.Label F) :=
  ((s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) ⧸ originalStableCokerIdeal31 s Q T

theorem originalStableCoker_mem31 (hnz : Function.Injective (fun p : P k I => F*p))
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    g ∈ originalStableCokerIdeal31 s Q T ↔
      ∃ M : Coh R, Module.Projective R M.M ∧
        ∃ (a : (s.entryCok Q.down).M →ₗ[R] M.M) (b : M.M →ₗ[R] (s.entryCok T.down).M),
          g = b.comp a := by
  constructor
  · rintro ⟨b,hb⟩
    letI : Module.Free R (literalOddFibreCoh31 s Q).M := literalOddFibre_free31 s Q
    exact ⟨literalOddFibreCoh31 s Q,inferInstance,literalCokerToOddFibre31 s Q,b,hb.symm⟩
  · rintro ⟨M,hM,a,b,hg⟩
    letI : Module.Projective R M.M := hM
    obtain ⟨x,hx⟩ := originalLiteralCoker_lift31 s hnz g
    obtain ⟨h,hh⟩ := originalLiteralCoker_factorProjective_boundary31 s x hnz a b (hx.trans hg)
    have e : Z2.literalBoundaryCycle31 (algebraMap k (P k I)) h = x := Subtype.ext hh
    refine ⟨literalOddFibreToCoker31 s h,?_⟩
    change (literalOddFibreToCoker31 s h).comp (literalCokerToOddFibre31 s Q) = g
    exact (onLiteralBoundary_factors31 s h).symm.trans
      ((congrArg (s.onLiteralClosedCoker31 (Q:=Q) (T:=T)) e).trans hx)

def originalStableCokerRead31 (c : (ℒ).Hom Q T 0) : originalStableCokerHom31 s Q T :=
  (originalStableCokerIdeal31 s Q T).mkQ (s.onLiteralClosedCoker31 (pick ((ℒ).hom Q T) 0 c))

theorem originalStableCokerRead_class31
    (hnz : Function.Injective (fun p : P k I => F*p)) (x : (ℒ).ZMap Q T 0) :
    originalStableCokerRead31 s (Table.degreeZero x) =
      (originalStableCokerIdeal31 s Q T).mkQ (s.onLiteralClosedCoker31 x) := by
  let r := pick ((ℒ).hom Q T) 0 (Table.degreeZero x)
  have hr : Table.degreeZero r = Table.degreeZero x := cls_pick _
  have hm : s.onLiteralClosedCoker31 r - s.onLiteralClosedCoker31 x ∈ originalStableCokerIdeal31 s Q T :=
    (originalStableCoker_mem31 s hnz _).2 ((originalLiteralStableCoker_class_iff31 s r x hnz).1 hr)
  apply sub_eq_zero.mp
  change (originalStableCokerIdeal31 s Q T).mkQ (s.onLiteralClosedCoker31 r) -
      (originalStableCokerIdeal31 s Q T).mkQ (s.onLiteralClosedCoker31 x) = 0
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2 hm

theorem originalStableCokerRead_bijective31 (hnz : Function.Injective (fun p : P k I => F*p)) :
    Function.Bijective (originalStableCokerRead31 s (Q:=Q) (T:=T)) := by
  constructor
  · intro c d h
    let x := pick ((ℒ).hom Q T) 0 c
    let y := pick ((ℒ).hom Q T) 0 d
    have hx : Table.degreeZero x = c := cls_pick _
    have hy : Table.degreeZero y = d := cls_pick _
    have hz : (originalStableCokerIdeal31 s Q T).mkQ
        (s.onLiteralClosedCoker31 x-s.onLiteralClosedCoker31 y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have hh := (originalStableCoker_mem31 s hnz _).1 ((Submodule.Quotient.mk_eq_zero _).1 hz)
    exact hx.symm.trans (((originalLiteralStableCoker_class_iff31 s x y hnz).2 hh).trans hy)
  · intro c
    obtain ⟨g,rfl⟩ := (originalStableCokerIdeal31 s Q T).mkQ_surjective c
    obtain ⟨x,hx⟩ := originalLiteralCoker_lift31 s hnz g
    refine ⟨Table.degreeZero x,?_⟩
    exact (originalStableCokerRead_class31 s hnz x).trans
      (congrArg (originalStableCokerIdeal31 s Q T).mkQ hx)

def originalStableCokerHomEquiv31 (hnz : Function.Injective (fun p : P k I => F*p)) :
    (ℒ).Hom Q T 0 ≃ originalStableCokerHom31 s Q T :=
  Equiv.ofBijective _ (originalStableCokerRead_bijective31 s hnz)

#print axioms originalStableCoker_mem31
#print axioms originalStableCokerRead_class31
#print axioms originalStableCokerRead_bijective31
#print axioms originalStableCokerHomEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
