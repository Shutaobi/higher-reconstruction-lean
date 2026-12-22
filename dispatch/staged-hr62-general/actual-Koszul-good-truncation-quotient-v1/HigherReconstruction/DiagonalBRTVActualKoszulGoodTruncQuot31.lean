import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncIdeal31

/-! The genuine quotient cochain and quotient map of the lower good
truncation. In particular a termwise finite bounded-above actual
complex becomes bounded after truncation. Here the actual h
descends; its two equations are a separate pointwise quotient test. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower BoundedCoh
universe u v
variable {R : Type u} [CommRing R]
set_option maxRecDepth 4300

def nativeGoodTruncCochain31 (D : Cochain.{u,v} R) (a : ℤ) : Cochain.{u,v} R where
  X i := D.X i ⧸ nativeGoodTruncIdeal31 D a i
  d i := (nativeGoodTruncIdeal31 D a i).mapQ (nativeGoodTruncIdeal31 D a (i+1)) (D.d i)
    (fun _ hx => nativeGoodTruncIdeal_d31 D a i hx)
  dd i z := by
    obtain ⟨x,rfl⟩ := (nativeGoodTruncIdeal31 D a i).mkQ_surjective z
    change (nativeGoodTruncIdeal31 D a (i+1+1)).mkQ (D.d (i+1) (D.d i x)) = 0
    rw [D.dd,map_zero]

def nativeGoodTruncProj31 (D : Cochain.{u,v} R) (a : ℤ) : Chain D (nativeGoodTruncCochain31 D a) :=
  ⟨fun i => (nativeGoodTruncIdeal31 D a i).mkQ,fun _ _ => rfl⟩

theorem nativeGoodTruncProj_surj31 (D : Cochain.{u,v} R) (a i : ℤ) :
    Function.Surjective ((nativeGoodTruncProj31 D a).app i) :=
  (nativeGoodTruncIdeal31 D a i).mkQ_surjective

theorem nativeGoodTruncCochain_below31 (D : Cochain.{u,v} R) {a i : ℤ} (hi : i < a) :
    Subsingleton ((nativeGoodTruncCochain31 D a).X i) := by
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 D a i x
  obtain ⟨y,rfl⟩ := nativeGoodTruncProj_surj31 D a i y
  apply (Submodule.Quotient.eq _).mpr
  rw [nativeGoodTruncIdeal31,if_pos hi]
  exact Submodule.mem_top

def nativeGoodTruncBounded31 (D : Cochain.{u,u} R) (a b : ℤ)
    (hfin : ∀ i, Module.Finite R (D.X i))
    (hupper : ∀ i, b < i → Subsingleton (D.X i)) : BoundedCoh R where
  cochain := nativeGoodTruncCochain31 D a
  finiteTerm i := by
    letI := hfin i
    exact Module.Finite.of_surjective ((nativeGoodTruncProj31 D a).app i)
      (nativeGoodTruncProj_surj31 D a i)
  lower := a
  upper := b
  outside i h := by
    rcases h with hb|hu
    · exact nativeGoodTruncCochain_below31 D hb
    · constructor
      intro x y
      obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 D a i x
      obtain ⟨y,rfl⟩ := nativeGoodTruncProj_surj31 D a i y
      exact congrArg ((nativeGoodTruncProj31 D a).app i) (@Subsingleton.elim _ (hupper i hu) x y)

variable {k I : Type u} [Field k] {F : P k I} (X : KoszulBounded31 F) (a : ℤ)

def actualKoszulGoodTruncBase31 : BoundedCoh (P k I) :=
  nativeGoodTruncBounded31 X.base.cochain a X.base.upper X.base.finiteTerm
    (fun i hi => X.base.outside i (.inr hi))

abbrev actualKoszulGoodTruncChain31 :
    Chain X.base.cochain (actualKoszulGoodTruncBase31 X a).cochain :=
  nativeGoodTruncProj31 X.base.cochain a

def actualKoszulGoodTruncH31 :
    Homogeneous (actualKoszulGoodTruncBase31 X a) (actualKoszulGoodTruncBase31 X a) (-1) :=
  fun i => (nativeGoodTruncIdeal31 X.base.cochain a i).mapQ
    (nativeGoodTruncIdeal31 X.base.cochain a (target i (-1))) (X.action.h i)
    (fun _ hx => actualKoszulGoodTruncIdeal_h31 X a i hx)

theorem actualKoszulGoodTruncH_onQuot31 (i : ℤ) (x : X.base.cochain.X i) :
    actualKoszulGoodTruncH31 X a i ((actualKoszulGoodTruncChain31 X a).app i x) =
      (actualKoszulGoodTruncChain31 X a).app (target i (-1)) (X.action.h i x) := rfl

#print axioms nativeGoodTruncCochain31
#print axioms nativeGoodTruncProj31
#print axioms nativeGoodTruncCochain_below31
#print axioms nativeGoodTruncBounded31
#print axioms actualKoszulGoodTruncBase31
#print axioms actualKoszulGoodTruncH_onQuot31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
