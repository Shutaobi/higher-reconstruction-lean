import HigherReconstruction.HHPrimitiveAdic

/-!
# Keep the selected first nonzero adic jet of the primitive

The actual tower here has level n = V / I^n V, so the input modulo I
is at level 1. Only the successive kernel complexes, not arbitrary
cocycle lifting, are used to extend this selected starting primitive.
-/
noncomputable section
namespace HigherReconstruction.Spine.Coefficients

theorem Complete.vanish_at_one {ι : Type*} {Ext : ι → Type*} {X : Slice}
    (L : Complete Ext X) (bound : ∀ i, Subsingleton (Ext i))
    (z : X.D) (hz : X.next z = 0) (x : (L.level 1).C)
    (hx : (L.level 1).d x = (L.atLevel 1).mid z) :
    ∃ h : X.C, X.d h = z ∧ (L.atLevel 1).low h = x := by
  let T := fun n => {a : (L.level n).C // (L.level n).d a = (L.atLevel n).mid z}
  let drop : ∀ n, T (n+1) → T n := fun n a =>
    ⟨(L.step n).low a.val, by rw [← (L.step n).comm, a.property, L.coherent]⟩
  have lift (n : ℕ) (a : T (n+1)) : ∃ b : T (n+1+1), drop (n+1) b = a := by
    have closed : (L.level (n+1+1)).next ((L.atLevel (n+1+1)).mid z) = 0 := by
      rw [← (L.atLevel (n+1+1)).commNext, hz, map_zero]
    have ha : (L.level (n+1)).d a.val =
        (L.step (n+1)).mid ((L.atLevel (n+1+1)).mid z) :=
      a.property.trans (L.coherent (n+1) z).symm
    obtain ⟨b,hb,he⟩ := (L.identify (n+1)).lift ((L.factors (n+1)).vanish bound)
      _ closed a.val ha
    exact ⟨⟨b,hb⟩,Subtype.ext he⟩
  obtain ⟨tail, head, step⟩ :=
    compatible_chain (T:=fun n => T (n+1)) (fun n => drop (n+1)) lift ⟨x,hx⟩
  let all : ∀ n, T n := fun
    | 0 => drop 0 (tail 0)
    | n+1 => tail n
  have comp (n : ℕ) : drop n (all (n+1)) = all n := by
    cases n with
    | zero => rfl
    | succ n => exact step n
  obtain ⟨h,hlevel⟩ := L.complete (fun n => (all n).val)
    (fun n => congrArg Subtype.val (comp n))
  refine ⟨h,L.separated _ _ (fun n => ?_), (hlevel 1).trans (congrArg Subtype.val head)⟩
  rw [(L.atLevel n).comm,hlevel,(all n).property]

#print axioms Complete.vanish_at_one
end HigherReconstruction.Spine.Coefficients

namespace HigherReconstruction.HHPrimitive
open BarTriangular HHBarMap Spine.Coefficients
universe u
variable {k C R A V : Type u} [Field k] [CommRing C] [Algebra k C]
    [Ring R] [Algebra k R] [AddCommGroup V] [Module k V] [Module R V] [Module C V]
    [IsScalarTower k R V] [IsScalarTower k C V] [SMulCommClass R C V]
    {g : A → ℤ} {u₀ : A} {p : ℤ}
variable (D : Differential k R g u₀)
    (I : Ideal C) [IsNoetherianRing C] [Module.Finite C V] [IsAdicComplete I C]
    [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
    {J : Type*} {Ext : J → Type*}
    (cmp : D.SimpleComparison p Ext) (bound : ∀ i, Subsingleton (Ext i))

include hI cmp bound in
theorem Differential.adic_primitive_prescribed
    (z : cochains k V g u₀ (p+1)) (hz : D.d V (p+1) z = 0)
    (x : cochains k (Jet R V I 1) g u₀ p)
    (hx : D.d (Jet R V I 1) p x =
      post g u₀ (p+1) ((reduce R V I 1).restrictScalars k) z) :
    ∃ h : cochains k V g u₀ p, D.d V p h = z ∧
      post g u₀ p ((reduce R V I 1).restrictScalars k) h = x :=
  (D.adicTower (V:=V) I hI cmp).vanish_at_one bound z hz x hx

#print axioms Differential.adic_primitive_prescribed
end HigherReconstruction.HHPrimitive

