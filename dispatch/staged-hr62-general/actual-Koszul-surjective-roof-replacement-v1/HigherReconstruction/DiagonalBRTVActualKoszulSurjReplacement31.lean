import HigherReconstruction.DiagonalBRTVActualKoszulProd31

/-! Adjoining an actual acyclic termwise cover gives a surjective
quasi representative of any actual K-quasi denominator. The inverse
in the already constructed native q31 is exactly represented by the
new denominator and the actual product projection. No acyclic
cover is postulated to exist here: it is supplied by the finite
strict construction on the specific target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B W : KoszulBounded31 F}

def nativeKoszulSurjReplacement31 (s : A ⟶ B) (b : W ⟶ B) : nativeKoszulProd31 A W ⟶ B :=
  nativeKoszulAdd31 (nativeKoszulProd_fst31 A W ≫ s) (nativeKoszulProd_snd31 A W ≫ b)

def nativeKoszulSurjReplacementIn31 (A W : KoszulBounded31 F) : A ⟶ nativeKoszulProd31 A W :=
  nativeKoszulProd_pair31 (𝟙 A) (nativeKoszulZero31 (A:=A) (B:=W))

theorem nativeKoszulSurjReplacementIn_fst31 :
    nativeKoszulSurjReplacementIn31 A W ≫ nativeKoszulProd_fst31 A W = 𝟙 A := by
  apply hom_ext31
  intro i x
  rfl

theorem nativeKoszulSurjReplacementIn_map31 (s : A ⟶ B) (b : W ⟶ B) :
    nativeKoszulSurjReplacementIn31 A W ≫ nativeKoszulSurjReplacement31 s b = s := by
  apply hom_ext31
  intro i x
  change s.val.app i x + b.val.app i 0 = s.val.app i x
  rw [map_zero,add_zero]

theorem nativeKoszulSurjReplacement_onto31 (s : A ⟶ B) (b : W ⟶ B)
    (hb : ∀ i, Function.Surjective (b.val.app i)) (i : ℤ) :
    Function.Surjective ((nativeKoszulSurjReplacement31 s b).val.app i) := by
  intro y
  obtain ⟨w,hw⟩ := hb i y
  refine ⟨(0,w),?_⟩
  change s.val.app i 0 + b.val.app i w = y
  rw [map_zero,zero_add,hw]

theorem nativeKoszulSurjReplacement_quasi31 (s : A ⟶ B) (b : W ⟶ B)
    (hs : quasi31 F s) (hW : DiagonalEnriched.Acyclic W.base.cochain) :
    quasi31 F (nativeKoszulSurjReplacement31 s b) := by
  constructor
  · intro n y hy
    obtain ⟨a,ha,t,ht⟩ := hs.lift n y hy
    refine ⟨(a,0),Prod.ext ha ?_,t,?_⟩
    · change W.base.cochain.d (n+1) 0 = 0
      exact map_zero (W.base.cochain.d (n+1))
    · change s.val.app (n+1) a + b.val.app (n+1) 0 + B.base.cochain.d n t = y
      rw [map_zero,add_zero]
      exact ht
  · intro n x hx h
    have hw : W.base.cochain.d (n+1) x.2 = 0 := congrArg Prod.snd hx
    obtain ⟨w,hw'⟩ := hW n x.2 hw
    obtain ⟨v,hv⟩ := h
    change B.base.cochain.d n v = s.val.app (n+1) x.1 + b.val.app (n+1) x.2 at hv
    have hr : B.base.cochain.d n (v-b.val.app n w)=s.val.app (n+1) x.1 := by
      rw [map_sub,b.val.comm,hw',hv,add_sub_cancel_right]
    have hx' : A.base.cochain.d (n+1) x.1 = 0 := congrArg Prod.fst hx
    obtain ⟨z,hz⟩ := hs.detect n x.1 hx' ⟨v-b.val.app n w,hr⟩
    exact ⟨(z,w),Prod.ext hz hw'⟩

theorem nativeKoszulSurjReplacement_inverse31 (s : A ⟶ B) (b : W ⟶ B)
    (hs : quasi31 F s) (hW : DiagonalEnriched.Acyclic W.base.cochain) :
    letI : IsIso ((q31 F).map s) := q31_inverts (F:=F) s hs
    letI : IsIso ((q31 F).map (nativeKoszulSurjReplacement31 s b)) :=
      q31_inverts (F:=F) _ (nativeKoszulSurjReplacement_quasi31 s b hs hW)
    inv ((q31 F).map s) =
      inv ((q31 F).map (nativeKoszulSurjReplacement31 s b)) ≫ (q31 F).map (nativeKoszulProd_fst31 A W) := by
  let Q := q31 F
  let g := nativeKoszulSurjReplacement31 s b
  let i := nativeKoszulSurjReplacementIn31 A W
  let p := nativeKoszulProd_fst31 A W
  dsimp only
  letI : IsIso (Q.map s) := q31_inverts (F:=F) s hs
  letI : IsIso (Q.map g) :=
    q31_inverts (F:=F) _ (nativeKoszulSurjReplacement_quasi31 s b hs hW)
  change inv (Q.map s) = inv (Q.map g) ≫ Q.map p
  have hf : Q.map s = Q.map i ≫ Q.map g := by
    rw [← Q.map_comp,nativeKoszulSurjReplacementIn_map31]
  have hp : Q.map i ≫ Q.map p = 𝟙 (Q.obj A) := by
    rw [← Q.map_comp,nativeKoszulSurjReplacementIn_fst31,Q.map_id]
  apply (cancel_epi (Q.map s)).mp
  calc
    Q.map s ≫ inv (Q.map s) = 𝟙 (Q.obj A) := IsIso.hom_inv_id _
    _ = Q.map i ≫ Q.map p := hp.symm
    _ = Q.map s ≫ (inv (Q.map g) ≫ Q.map p) := by
      rw [hf,Category.assoc,IsIso.hom_inv_id_assoc]

#print axioms nativeKoszulSurjReplacementIn_map31
#print axioms nativeKoszulSurjReplacement_onto31
#print axioms nativeKoszulSurjReplacement_quasi31
#print axioms nativeKoszulSurjReplacement_inverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
