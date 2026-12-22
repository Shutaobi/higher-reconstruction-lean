import HigherReconstruction.DiagonalBRTVOriginalLiteralFreeLineKernel31
import Mathlib.Algebra.Module.Projective

/-! The stable kernel for the original literal cokernel map, proved
by taking the true rank-one primitives and summing coordinates of
a finite free factor. The converse uses the actual odd fibre. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev stableKernelTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => stableKernelTable31 F

private theorem onLiteralClosedCoker_zero31 :
    s.onLiteralClosedCoker31 (0 : (ℒ).ZMap Q T 0) = 0 := by
  simpa only [sub_self] using
    (s.onLiteralClosedCoker_sub31 (0 : (ℒ).ZMap Q T 0) 0)

def originalLiteralCokerAdditive31 :
    (ℒ).ZMap Q T 0 →+ ((s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) where
  toFun := s.onLiteralClosedCoker31
  map_zero' := onLiteralClosedCoker_zero31 s
  map_add' x y := by
    calc
      _ = s.onLiteralClosedCoker31 (x-(0-y)) := by rw [zero_sub,sub_neg_eq_add]
      _ = _ := by
        rw [s.onLiteralClosedCoker_sub31,s.onLiteralClosedCoker_sub31,onLiteralClosedCoker_zero31,
          zero_sub,sub_neg_eq_add]

theorem originalLiteralCoker_factorFreeFinite_boundary31 {n : ℕ}
    (x : (ℒ).ZMap Q T 0) (hnz : Function.Injective (fun p : P k I => F*p))
    (a : (s.entryCok Q.down).M →ₗ[R] (Fin n → R)) (b : (Fin n → R) →ₗ[R] (s.entryCok T.down).M)
    (hx : s.onLiteralClosedCoker31 x = b.comp a) :
    ∃ h : ((ℒ).hom Q T).X (-1), ((ℒ).hom Q T).d (-1) h = x.val := by
  classical
  let l (j : Fin n) : (s.entryCok Q.down).M →ₗ[R] R := (LinearMap.proj j).comp a
  let r (j : Fin n) : R →ₗ[R] (s.entryCok T.down).M := b.comp (LinearMap.single R (fun _ => R) j)
  let g j := (r j).comp (l j)
  have hg : (∑ j, g j) = b.comp a := LinearMap.ext fun z => by
    rw [LinearMap.sum_apply]
    change (∑ j, b (Pi.single j (a z j))) = b (a z)
    rw [← map_sum,Finset.univ_sum_single]
  have H (j : Fin n) : ∃ c : (ℒ).ZMap Q T 0,
      s.onLiteralClosedCoker31 c = g j ∧
      ∃ h : ((ℒ).hom Q T).X (-1), ((ℒ).hom Q T).d (-1) h = c.val := by
    obtain ⟨c,hc⟩ := originalLiteralCoker_lift31 s hnz (g j)
    exact ⟨c,hc,originalLiteralCoker_factorFreeLine_boundary31 s c hnz (l j) (r j) hc⟩
  choose c hc w hw using H
  let C : (ℒ).ZMap Q T 0 := ∑ j, c j
  have hC : s.onLiteralClosedCoker31 C = b.comp a := by
    change originalLiteralCokerAdditive31 s (∑ j, c j) = b.comp a
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun j _ => hc j)).trans hg
  have hzero : s.onLiteralClosedCoker31 (x-C) = 0 := by
    rw [s.onLiteralClosedCoker_sub31,hx,hC,sub_self]
  obtain ⟨v,hv⟩ := originalLiteralZeroCoker_boundary31 s (x-C) hnz hzero
  have hsum : ((ℒ).hom Q T).d (-1) (∑ j, w j) = C.val := by
    rw [map_sum]
    have h' : (∑ j, ((ℒ).hom Q T).d (-1) (w j)) = ∑ j, (c j).val :=
      Finset.sum_congr rfl (fun j _ => hw j)
    exact h'.trans
      (map_sum (DiagonalClasses.cycles ((ℒ).hom Q T) 0).subtype (fun j => c j) Finset.univ).symm
  refine ⟨v+∑ j, w j,?_⟩
  rw [map_add,hv,hsum]
  exact sub_add_cancel _ _

theorem originalLiteralCoker_factorProjective_boundary31
    (x : (ℒ).ZMap Q T 0) (hnz : Function.Injective (fun p : P k I => F*p))
    {M : Coh R} [Module.Projective R M.M]
    (a : (s.entryCok Q.down).M →ₗ[R] M.M) (b : M.M →ₗ[R] (s.entryCok T.down).M)
    (hx : s.onLiteralClosedCoker31 x = b.comp a) :
    ∃ h : ((ℒ).hom Q T).X (-1), ((ℒ).hom Q T).d (-1) h = x.val := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R M.M
  obtain ⟨i,hi⟩ := Module.projective_lifting_property p (LinearMap.id : M.M →ₗ[R] M.M) hp
  refine originalLiteralCoker_factorFreeFinite_boundary31 s x hnz (i.comp a) (b.comp p) ?_
  rw [hx]
  exact LinearMap.ext fun z => (congrArg b (LinearMap.congr_fun hi (a z))).symm

theorem originalLiteralCoker_stableKernel31 (x : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    (∃ h : ((ℒ).hom Q T).X (-1), ((ℒ).hom Q T).d (-1) h = x.val) ↔
      ∃ M : Coh R, Module.Projective R M.M ∧
        ∃ (a : (s.entryCok Q.down).M →ₗ[R] M.M) (b : M.M →ₗ[R] (s.entryCok T.down).M),
          s.onLiteralClosedCoker31 x = b.comp a := by
  constructor
  · rintro ⟨h,hd⟩
    have e : Z2.literalBoundaryCycle31 (algebraMap k (P k I)) h = x := Subtype.ext hd
    letI : Module.Free R (literalOddFibreCoh31 s Q).M := literalOddFibre_free31 s Q
    refine ⟨literalOddFibreCoh31 s Q,inferInstance,literalCokerToOddFibre31 s Q,
      literalOddFibreToCoker31 s h,?_⟩
    rw [← e]
    exact onLiteralBoundary_factors31 s h
  · rintro ⟨M,hM,a,b,h⟩
    letI : Module.Projective R M.M := hM
    exact originalLiteralCoker_factorProjective_boundary31 s x hnz a b h

#print axioms originalLiteralCokerAdditive31
#print axioms originalLiteralCoker_factorFreeFinite_boundary31
#print axioms originalLiteralCoker_factorProjective_boundary31
#print axioms originalLiteralCoker_stableKernel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
