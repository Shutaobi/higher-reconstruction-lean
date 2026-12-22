import HigherReconstruction.DiagonalBRTVBoundedNativeCone31
import Mathlib.Algebra.Module.Projective

/-! An actual bounded coherent complex with finite projective terms is
a strict retract of a bounded finite free complex. On zero terms the
chosen free term is zero, so the original bounds are unchanged. This
works over the given R and uses no local-freeness theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]
set_option maxRecDepth 4300

structure NativeBoundedTermFreeFrame31 (A : BoundedCoh R) (i : ℤ) where
  rank : ℕ
  inc : A.cochain.X i →ₗ[R] (Fin rank → R)
  proj : (Fin rank → R) →ₗ[R] A.cochain.X i
  split : proj.comp inc = LinearMap.id
  rank_subsingleton : Subsingleton (A.cochain.X i) → rank = 0

def nativeBoundedTermFreeFrame31 (A : BoundedCoh R) (i : ℤ)
    (hp : Module.Projective R (A.cochain.X i)) : NativeBoundedTermFreeFrame31 A i := by
  classical
  apply Classical.choice
  by_cases hz : Subsingleton (A.cochain.X i)
  · exact ⟨⟨0,0,0,LinearMap.ext (fun x => hz.allEq _ x),fun _ => rfl⟩⟩
  · letI : Module.Projective R (A.cochain.X i) := hp
    letI : Module.Finite R (A.cochain.X i) := A.finiteTerm i
    obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=R) (M:=A.cochain.X i)
    let p := Fintype.linearCombination R v
    have hs : Function.Surjective p := LinearMap.range_eq_top.mp (by
      change LinearMap.range (Fintype.linearCombination R v) = ⊤
      rw [Fintype.range_linearCombination,hv])
    obtain ⟨j,hj⟩ := Module.projective_lifting_property p LinearMap.id hs
    exact ⟨⟨n,j,p,hj,fun h => (hz h).elim⟩⟩

abbrev NativeBoundedFreeFrames31 (A : BoundedCoh R) := ∀ i, NativeBoundedTermFreeFrame31 A i

def nativeBoundedFreeFrames31 (A : BoundedCoh R) (hp : ∀ i, Module.Projective R (A.cochain.X i)) :
    NativeBoundedFreeFrames31 A :=
  fun i => nativeBoundedTermFreeFrame31 A i (hp i)

theorem nativeBoundedFreeFrame_split_app31 {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
    (i : ℤ) (x : A.cochain.X i) : (e i).proj ((e i).inc x) = x :=
  LinearMap.congr_fun (e i).split x

def nativeBoundedFreeFrameComplex31 {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A) :
    BoundedCoh R where
  cochain := {
    X := fun i => Fin (e i).rank → R
    d := fun i => (e (i+1)).inc.comp ((A.cochain.d i).comp (e i).proj)
    dd := fun i x => by
      change (e ((i+1)+1)).inc (A.cochain.d (i+1)
        ((e (i+1)).proj ((e (i+1)).inc (A.cochain.d i ((e i).proj x))))) = 0
      rw [nativeBoundedFreeFrame_split_app31 e,A.cochain.dd,map_zero] }
  finiteTerm _ := inferInstance
  lower := A.lower
  upper := A.upper
  outside i h := by
    have hi := (e i).rank_subsingleton (A.outside i h)
    change Subsingleton (Fin (e i).rank → R)
    rw [hi]
    exact ⟨fun _ _ => funext fun j => Fin.elim0 j⟩

def nativeBoundedFreeFrameIn31 {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A) :
    Chain A.cochain (nativeBoundedFreeFrameComplex31 e).cochain where
  app i := (e i).inc
  comm i x := by
    change (e (i+1)).inc (A.cochain.d i ((e i).proj ((e i).inc x))) =
      (e (i+1)).inc (A.cochain.d i x)
    rw [nativeBoundedFreeFrame_split_app31 e]

def nativeBoundedFreeFrameOut31 {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A) :
    Chain (nativeBoundedFreeFrameComplex31 e).cochain A.cochain where
  app i := (e i).proj
  comm i x := by
    change A.cochain.d i ((e i).proj x) =
      (e (i+1)).proj ((e (i+1)).inc (A.cochain.d i ((e i).proj x)))
    rw [nativeBoundedFreeFrame_split_app31 e]

private theorem nativeBoundedFreeChainExt31 {A B : BoundedCoh R} {f g : Chain A.cochain B.cochain}
    (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have hh : f.app = g.app := funext fun i => LinearMap.ext (h i)
  cases f
  cases g
  cases hh
  rfl

theorem nativeBoundedFreeFrameRetract31 {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A) :
    Chain.comp (nativeBoundedFreeFrameOut31 e) (nativeBoundedFreeFrameIn31 e) = Chain.id A.cochain :=
  nativeBoundedFreeChainExt31 (nativeBoundedFreeFrame_split_app31 e)

#print axioms nativeBoundedFreeFrames31
#print axioms nativeBoundedFreeFrameComplex31
#print axioms nativeBoundedFreeFrameRetract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
