import D5ActualExtendedMarkedOppositeUniversal
import HigherReconstruction.PaperJoins.Sec081OriginalBCLSameRawDifferentContractionNegativeRead

/-! Named quiver generators detect the *strict raw* part of two BCL maps.
The two strict maps are over k; in particular the DG target is not supposed
to be an algebra over the source's Cartan/central base R. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.BarRead
open Moment.Transfer Moment.Transfer.Extending
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic BarCoderivation
open PeifferBar PeifferBar.Adjoined
universe u v
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {R Λ : Type u} [CommRing R] [Ring Λ] [Algebra R Λ]
variable {b : Weyl.Vec R}

/-- Uniqueness as *ring maps*. Their common action on R need not be
central in the entire codomain. The equalizer is taken inside the source,
which is why an R-algebra structure on A is unnecessary. -/
theorem originalRawRingMapsAgreeOnMarkedCartan81
    (D : Extended b Λ) (univ : Universal D) {A : Type v} [Ring A]
    (F G : Λ →+* A)
    (base : ∀ r : R, F (algebraMap R Λ r) = G (algebraMap R Λ r))
    (vertices : ∀ j, F (D.E j) = G (D.E j))
    (arrows : ∀ a, F (D.X a) = G (D.X a))
    (out : F D.U = G D.U) (back : F D.Z = G D.Z) : F = G := by
  let C : Subalgebra R Λ :=
    { carrier := {z | F z = G z}
      mul_mem' := by
        intro x y hx hy
        change F x = G x at hx
        change F y = G y at hy
        exact (map_mul F x y).trans ((congrArg₂ (· * ·) hx hy).trans (map_mul G x y).symm)
      one_mem' := (map_one F).trans (map_one G).symm
      add_mem' := by
        intro x y hx hy
        change F x = G x at hx
        change F y = G y at hy
        exact (map_add F x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add G x y).symm)
      zero_mem' := (map_zero F).trans (map_zero G).symm
      algebraMap_mem' := base }
  let H : Extended b C :=
    { E := fun j => ⟨D.E j, vertices j⟩
      X := fun a => ⟨D.X a, arrows a⟩
      U := ⟨D.U, out⟩
      Z := ⟨D.Z, back⟩
      ortho := by
        intro j l
        apply Subtype.ext
        by_cases q : j = l
        · simpa only [if_pos q] using D.ortho j l
        · simpa only [if_neg q] using D.ortho j l
      source := fun a => Subtype.ext (D.source a)
      target := fun a => Subtype.ext (D.target a)
      sourceU := Subtype.ext D.sourceU
      targetU := Subtype.ext D.targetU
      sourceZ := Subtype.ext D.sourceZ
      targetZ := Subtype.ext D.targetZ
      extra := Subtype.ext D.extra
      first := Subtype.ext D.first
      second := Subtype.ext D.second
      fork := Subtype.ext D.fork
      pos := Subtype.ext D.pos
      neg := Subtype.ext D.neg
      one := Subtype.ext D.one }
  obtain ⟨j, hj, _⟩ := univ H
  obtain ⟨m, _, uniq⟩ := univ D
  have hj' : C.val.comp j = m := uniq _
    ⟨fun i => congrArg Subtype.val (hj.1 i),
     fun a => congrArg Subtype.val (hj.2.1 a),
     congrArg Subtype.val hj.2.2.1, congrArg Subtype.val hj.2.2.2⟩
  have hid : AlgHom.id R Λ = m := uniq _ ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  have rend : C.val.comp j = AlgHom.id R Λ := hj'.trans hid.symm
  apply DFunLike.ext
  intro x
  have hx : (j x).val = x := DFunLike.congr_fun rend x
  have h : F (j x).val = G (j x).val := (j x).property
  simpa only [hx] using h

/-- The previous all-raw-coefficients hypothesis is gone: check the same
structural base and the six vertex marks, directed finite arrows and
extending pair. Nothing about h or equality in H⁰ is needed. -/
theorem originalDifferentContractorsNegativeReadOnMarkedCartan81
    {k : Type u} [Field k] [Algebra k Λ] (W : HAdjoin.Data k Λ)
    [Nontrivial W.words.fragment.H0] {B : AlgebraDG k}
    (f g : StrictDG (full W).W (full W).d B.W B.d)
    (D : Extended b Λ) (univ : Universal D)
    (base : ∀ r : R, f.alg (W.i (algebraMap R Λ r)) = g.alg (W.i (algebraMap R Λ r)))
    (vertices : ∀ j, f.alg (W.i (D.E j)) = g.alg (W.i (D.E j)))
    (arrows : ∀ a, f.alg (W.i (D.X a)) = g.alg (W.i (D.X a)))
    (out : f.alg (W.i D.U) = g.alg (W.i D.U))
    (back : f.alg (W.i D.Z) = g.alg (W.i D.Z)) :
    g.onH (-1) = f.onH (-1) := by
  have h := originalRawRingMapsAgreeOnMarkedCartan81 D univ
    (f.alg.comp W.i).toRingHom (g.alg.comp W.i).toRingHom base vertices arrows out back
  exact originalDifferentContractorsNegativeRead81 W f g (fun x => DFunLike.congr_fun h x)

#print axioms originalRawRingMapsAgreeOnMarkedCartan81
#print axioms originalDifferentContractorsNegativeReadOnMarkedCartan81
end HigherReconstruction.D5Contact.Formal.Geometry.BarRead
end
