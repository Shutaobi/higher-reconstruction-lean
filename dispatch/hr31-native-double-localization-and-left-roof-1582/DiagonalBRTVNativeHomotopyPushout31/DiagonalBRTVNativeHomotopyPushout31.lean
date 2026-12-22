import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! A homotopy pushout of literal bounded coherent maps with a common
domain. It is the native cone of (f,-s), not a diagram in a replacement
category. This file supplies precisely the square up to native homotopy. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
open CategoryTheory
open DiagonalTower (Chain)
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R]

private theorem finiteProd (P Q : Type u) [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (hP : Module.Finite R P) (hQ : Module.Finite R Q) :
    Module.Finite R (P × Q) := by
  obtain ⟨S, hSf, hSs⟩ := Submodule.fg_def.mp hP.1
  obtain ⟨T, hTf, hTs⟩ := Submodule.fg_def.mp hQ.1
  refine ⟨Submodule.fg_def.mpr
    ⟨LinearMap.inl R P Q '' S ∪ LinearMap.inr R P Q '' T,
      (hSf.image (LinearMap.inl R P Q)).union (hTf.image (LinearMap.inr R P Q)), ?_⟩⟩
  rw [LinearMap.span_inl_union_inr, hSs, hTs, Submodule.prod_top]

def pairComplex31 (B A : BoundedCoh R) : BoundedCoh R where
  cochain := {
    X := fun i => B.cochain.X i × A.cochain.X i
    d := fun i => ((B.cochain.d i).comp (LinearMap.fst R _ _)).prod
      ((A.cochain.d i).comp (LinearMap.snd R _ _))
    dd := by
      intro i x
      exact Prod.ext (B.cochain.dd i x.1) (A.cochain.dd i x.2) }
  finiteTerm := fun i => finiteProd _ _ (B.finiteTerm i) (A.finiteTerm i)
  lower := min B.lower A.lower
  upper := max B.upper A.upper
  outside := by
    intro i h
    change i < min B.lower A.lower ∨ max B.upper A.upper < i at h
    have hB : i < B.lower ∨ B.upper < i := by
      rcases h with h | h
      · exact Or.inl (lt_of_lt_of_le h (min_le_left _ _))
      · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) h)
    have hA : i < A.lower ∨ A.upper < i := by
      rcases h with h | h
      · exact Or.inl (lt_of_lt_of_le h (min_le_right _ _))
      · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) h)
    letI : Subsingleton (B.cochain.X i) := B.outside i hB
    letI : Subsingleton (A.cochain.X i) := A.outside i hA
    change Subsingleton (B.cochain.X i × A.cochain.X i)
    infer_instance

variable {Z A B : BoundedCoh R}
variable (s : Chain Z.cochain A.cochain) (f : Chain Z.cochain B.cochain)

def pairMap31 : Chain Z.cochain (pairComplex31 B A).cochain where
  app i := (f.app i).prod (-s.app i)
  comm i x := by
    apply Prod.ext
    · exact f.comm i x
    · change A.cochain.d i (-s.app i x) = -(s.app (i+1) (Z.cochain.d i x))
      rw [map_neg, s.comm]

def pushout31 : BoundedCoh R :=
  chainCone31 (A:=Z) (B:=pairComplex31 B A) (pairMap31 s f)

abbrev PushTerm31 (Z A B : BoundedCoh R) (i : ℤ) :=
  (B.cochain.X i × A.cochain.X i) × Z.cochain.X (i+1)

theorem pushout_d31 (i : ℤ) (x : PushTerm31 Z A B i) :
    (pushout31 s f).cochain.d i x =
      ((B.cochain.d i x.1.1 + f.app (i+1) x.2,
        A.cochain.d i x.1.2 + -(s.app (i+1) x.2)),
        -(Z.cochain.d (i+1) x.2)) := rfl

def pushInB31 : Chain B.cochain (pushout31 s f).cochain where
  app _ := (LinearMap.id.prod 0).prod 0
  comm i x := by
    change (pushout31 s f).cochain.d i ((x,0),0) =
      ((B.cochain.d i x, 0),0)
    rw [pushout_d31]
    simp only [map_zero, neg_zero, add_zero]

def pushInA31 : Chain A.cochain (pushout31 s f).cochain where
  app _ := ((0 : A.cochain.X _ →ₗ[R] B.cochain.X _).prod LinearMap.id).prod 0
  comm i x := by
    change (pushout31 s f).cochain.d i ((0,x),0) =
      ((0, A.cochain.d i x),0)
    rw [pushout_d31]
    simp only [map_zero, neg_zero, add_zero]

/-- The third coordinate is exactly the needed homotopy with plus
sign in the formula dH+Hd = j_B f - j_A s. -/
theorem pushout_homotopy31 :
    NativeHomotopic (A:=Z) (B:=pushout31 s f)
      (Chain.comp (pushInB31 s f) f) (Chain.comp (pushInA31 s f) s) := by
  refine ⟨fun i => (0 : Z.cochain.X (i+1) →ₗ[R] (pairComplex31 B A).cochain.X i).prod
    LinearMap.id, ?_⟩
  intro i x
  apply Prod.ext
  · apply Prod.ext
    · change f.app (i+1) x - 0 = (B.cochain.d i 0 + f.app (i+1) x) + 0
      rw [map_zero, zero_add, add_zero, sub_zero]
    · change 0 - s.app (i+1) x = (A.cochain.d i 0 + -(s.app (i+1) x)) + 0
      rw [zero_sub, map_zero, zero_add, add_zero]
  · change (0 : Z.cochain.X (i+1+1)) - 0 =
      -(Z.cochain.d (i+1) x) + Z.cochain.d (i+1) x
    rw [sub_zero, neg_add_cancel]

#print axioms pairComplex31
#print axioms pushout_d31
#print axioms pushInB31
#print axioms pushInA31
#print axioms pushout_homotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
end
