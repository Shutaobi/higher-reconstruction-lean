import HigherReconstruction.PDContraction

/-!
# From an underlying ordinary quasi-isomorphism to a contractible cone

Test cone labels are B(n+1) ⊕ A(n) with d(w,v)=(-dw-fv,dv).
The dual cone convention agrees with CompletedFiltration.ConeExact.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

namespace Arrow
variable (F : Arrow A B)

def coneD : Module.End k (W × V) :=
  ((-B.d.comp (LinearMap.fst k W V) - F.f.comp (LinearMap.snd k W V)).prod
    (A.d.comp (LinearMap.snd k W V)))

theorem coneD_apply (w : W) (v : V) : F.coneD (w,v) = (-B.d w - F.f v,A.d v) := rfl

theorem coneCover :
    (⨆ n, (B.C (n+1)).prod (A.C n)) = ⊤ := by
  let U := ⨆ n, (B.C (n+1)).prod (A.C n)
  have h₁ : ∀ w : W, (w,(0:V)) ∈ U := by
    refine B.generate (fun w => (w,(0:V)) ∈ U) U.zero_mem ?_ ?_
    · intro x y hx hy; simpa using U.add_mem hx hy
    · intro n w hw
      exact (le_iSup (fun j => (B.C (j+1)).prod (A.C j)) (n-1))
        (show (w,(0:V)) ∈ (B.C (n-1+1)).prod (A.C (n-1)) from
          ⟨by simpa using hw,(A.C _).zero_mem⟩)
  have h₂ : ∀ v : V, ((0:W),v) ∈ U := by
    refine A.generate (fun v => ((0:W),v) ∈ U) U.zero_mem ?_ ?_
    · intro x y hx hy; simpa using U.add_mem hx hy
    · intro n v hv
      exact (le_iSup (fun j => (B.C (j+1)).prod (A.C j)) n)
        (show ((0:W),v) ∈ (B.C (n+1)).prod (A.C n) from ⟨(B.C _).zero_mem,hv⟩)
  refine top_unique ?_; rintro ⟨w,v⟩ _
  simpa using U.add_mem (h₁ w) (h₂ v)

def testCone : Discrete k (W × V) where
  C n := (B.C (n+1)).prod (A.C n)
  proj n := (B.proj (n+1)).prodMap (A.proj n)
  image n x := ⟨B.image _ _,A.image _ _⟩
  onPiece := by
    rintro m ⟨w,v⟩ ⟨hw,hv⟩ n
    change (B.proj (n+1) w,A.proj n v) = if m=n then (w,v) else 0
    by_cases h : m=n
    · subst m; rw [B.proj_same hw,A.proj_same hv,if_pos rfl]
    · rw [B.proj_ne hw (show m+1 ≠ n+1 by omega), A.proj_ne hv h,if_neg h]; rfl
  cover := coneCover
  nonpos := by
    rintro n ⟨w,v⟩ hn ⟨hw,hv⟩
    exact Prod.ext (B.nonpos (show 0 < n+1 by omega) hw) (A.nonpos hn hv)
  d := F.coneD
  sq := by
    rintro ⟨w,v⟩
    rw [F.coneD_apply,F.coneD_apply,map_sub,map_neg,B.sq,A.sq,F.comm]
    simp
  shift := by
    rintro n ⟨w,v⟩ ⟨hw,hv⟩
    rw [F.coneD_apply]
    refine ⟨?_,A.shift hv⟩
    rw [sub_add_cancel]
    exact (B.C n).sub_mem ((B.C n).neg_mem (by simpa using B.shift hw)) (F.graded hv)

theorem cone_annihilation (h : F.Good) : F.testCone.Annihilation := by
  intro n l hl hd
  let a : Dual k W := l.comp (LinearMap.inl k W V)
  let b : Dual k V := l.comp (LinearMap.inr k W V)
  have split (w : W) (v : V) : l (w,v) = a w + b v := by
    change _ = l (w,0) + l (0,v)
    rw [← map_add]; simp
  have ha : a ∈ B.pc.C (n+1) := by
    intro m hm w hw
    exact hl (m-1) (by omega) (w,0) ⟨by simpa [testCone] using hw,(A.C _).zero_mem⟩
  have hb : b ∈ A.pc.C n := by
    intro m hm v hv
    exact hl m hm (0,v) ⟨(B.C _).zero_mem,hv⟩
  have he (w : W) (v : V) : a (-B.d w - F.f v) + b (A.d v) = 0 :=
    (split _ _).symm.trans (LinearMap.congr_fun hd (w,v))
  have hda : B.pc.d a = 0 := by
    ext w
    change a (B.d w) = 0
    simpa using he w 0
  have hdb : A.pc.d b = F.pc.f a := by
    ext v
    change b (A.d v) = a (F.f v)
    symm
    exact neg_add_eq_zero.mp (by simpa using he 0 v)
  obtain ⟨u,t,_,_,hu,ht⟩ := QuasiIso.cone h n a b ha hb hda hdb
  rintro ⟨w,v⟩ _ hz
  have hw : -B.d w - F.f v = 0 := congrArg Prod.fst hz
  have hv : A.d v = 0 := congrArg Prod.snd hz
  rw [split, hu, ht]
  change u (B.d w) + (u (F.f v) + t (A.d v)) = 0
  rw [hv,map_zero,add_zero,← map_add,← sub_eq_zero.mp hw,add_neg_cancel,map_zero]

theorem cone_contract (h : F.Good) : Nonempty F.testCone.Contraction :=
  F.testCone.contract (F.testCone.exact_of_annihilation (F.cone_annihilation h))

#print axioms cone_contract
end Arrow
end HigherReconstruction.PCDual

