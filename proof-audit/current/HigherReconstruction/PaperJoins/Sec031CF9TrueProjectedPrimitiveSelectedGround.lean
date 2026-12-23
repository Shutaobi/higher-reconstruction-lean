import HigherReconstruction.PaperJoins.Sec031CF9ChosenPalettePhysicalDomain
import HigherReconstruction.PaperJoins.Sec031CFOriginalPostMuGroundPeriod

/-! The value BEFORE taking a chosen-palette coefficient. No Star, (7),
coalgebra map, or identification of two palettes is part of that value. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic
open PolyComparison PolyComparison.Flow Grid.Sym.Power
open scoped Classical DirectSum
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 650000
set_option maxRecDepth 4500

/-- The same algebra element, in a possibly different basis, has only
coefficients of the very same two degrees. In particular the sign data
fed to the tensor operator do not change under this finite expansion. -/
theorem CF9_basis_change_degree31 (P Q : Palette k I) (x : E P) (y : E Q)
    (hy : y ∈ (Q.basic.repr (P.basic x)).support) :
    (Taylor.internal Q false y,Taylor.exterior Q y) =
      (Taylor.internal P false x,Taylor.exterior P x) :=
  Hom.coord Q (Hom.basic P x) y hy

private theorem CF9_ground_chart31 (P : Palette k I) (x : E P) (v : List I)
    (hv : Unary.wedge k v = (x.1 : Exterior k I)) :
    P.basic x = period k x.2 • Unary.wedge k v ∧
    Taylor.internal P false x = 2*x.2 + (v.length : ℤ) := by
  have e : P.basic x = period k x.2 • Unary.wedge k v := by
    rw [P.basic_eq]
    change period k x.2 • (x.1 : Exterior k I) = _
    rw [hv]
  have hb : Hom (P.basic x) ((2*x.2,0) + ((v.length:ℤ),(v.length:ℤ))) := by
    rw [e]
    exact (Hom.gen (k:=k) v).translate x.2
  have hz : x ∈ (P.basic.repr (P.basic x)).support := by simp
  exact ⟨e, congrArg Prod.fst (Hom.coord P hb x hz)⟩

/-- Ordered CF graph operator on literal homogeneous ground monomials.
There is no Palette in this type or definition; every source is the
actual log-key ordinary polynomial, with its original Fourier shift. -/
def CF9_raw_on_monomials31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    {m : ℕ} (r : Fin m → ℤ) (v : Fin m → List I) : List (Weight.Key I) → Exterior k I
  | [] => 0
  | a::l => cf9PhysicalTopLinear31 (b:=l.length) (m:=m) W o
      (fun i => Grid.deg ((a::l).get i) + 1) (fun i => 2*r i + ((v i).length:ℤ))
      (word (Sum.elim (Grid.CFSource.ordinary k o ∘ (a::l).get)
        (fun i => Grid.CFSource.Relabel.slot o 0 (period k (r i) • Unary.wedge k (v i)))))

/-- CF's positive invariant normalization on the preceding *algebra value*,
rather than on all coefficients of an assumed target row. -/
def CF9_value_on_norm31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    {b m : ℕ} (X : Fin (b+1) → Weight.Key I) (r : Fin m → ℤ) (v : Fin m → List I) :
    Exterior k I :=
  ((b+1).factorial : k)⁻¹ • ∑ π : Equiv.Perm (Fin (b+1)), Grid.Sym.orientation k X π •
    CF9_raw_on_monomials31 W o r v (List.ofFn (X ∘ π))

private theorem CF9_raw_chosen31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    (P : Palette k I) (xs : List (Weight.Key I)) (w : List (E P))
    (v : Fin w.length → List I)
    (hv : ∀ i, Unary.wedge k (v i) = ((w.get i).1 : Exterior k I)) :
    cf9PhysicalBasisRows31 W o P xs w =
      P.basic.repr (CF9_raw_on_monomials31 W o (fun i => (w.get i).2) v xs) := by
  cases xs with
  | nil =>
    change 0 = P.basic.repr 0
    exact (map_zero P.basic.repr).symm
  | cons a l =>
    have hd : Taylor.internal P false ∘ w.get =
        fun i => 2*(w.get i).2 + ((v i).length:ℤ) :=
      funext fun i => (CF9_ground_chart31 P _ _ (hv i)).2
    have hg : (fun i : Fin w.length => Grid.CFSource.Relabel.slot o 0 (P.basic (w.get i))) =
        fun i => Grid.CFSource.Relabel.slot o 0 (period k (w.get i).2 • Unary.wedge k (v i)) :=
      funext fun i => congrArg (fun z : Exterior k I => Grid.CFSource.Relabel.slot o 0 z) (CF9_ground_chart31 P _ _ (hv i)).1
    change P.basic.repr
      (cf9PhysicalTopLinear31 (b:=l.length) (m:=w.length) W o
        (fun i => Grid.deg ((a::l).get i) + 1) (Taylor.internal P false ∘ w.get)
        (word (Sum.elim (Grid.CFSource.ordinary k o ∘ (a::l).get)
          (fun i => Grid.CFSource.Relabel.slot o 0 (P.basic (w.get i)))))) =
      P.basic.repr
        (cf9PhysicalTopLinear31 (b:=l.length) (m:=w.length) W o
          (fun i => Grid.deg ((a::l).get i) + 1)
          (fun i => 2*(w.get i).2 + ((v i).length:ℤ))
          (word (Sum.elim (Grid.CFSource.ordinary k o ∘ (a::l).get)
            (fun i => Grid.CFSource.Relabel.slot o 0
              (period k (w.get i).2 • Unary.wedge k (v i))))))
    rw [hd,hg]

/-- For EACH choice of representatives of the actual ground labels, the
projected linear component on the undivided norm is the chosen basis read
of one common algebra element. This includes every output label. -/
theorem CF9_pointed_monomial_coefficient31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    (P : Palette k I) {b : ℕ} (X : Fin (b+1) → Weight.Key I) (w : List (E P))
    (v : Fin w.length → List I)
    (hv : ∀ i, Unary.wedge k (v i) = ((w.get i).1 : Exterior k I)) (y : E P) :
    cf9PointedRead31 W o P w y
      (DirectSum.lof k ℕ (fun r => Grid.Sym.Power.Inv k I (r+1)) b (polarized k X)) =
      (P.basic.repr (CF9_value_on_norm31 W o X (fun i => (w.get i).2) v)) y := by
  have e : Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) (b+1) (polarized k X) w =
      P.basic.repr (CF9_value_on_norm31 W o X (fun i => (w.get i).2) v) := by
    let atW := (LinearMap.proj w : Arrays P →ₗ[k] (E P →₀ k))
    change atW (Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) (b+1) (polarized k X)) = _
    rw [Grid.Sym.Power.evaluate_word,Grid.Sym.average_at]
    unfold CF9_value_on_norm31
    simp only [map_smul,map_sum]
    apply congrArg (fun z : (E P →₀ k) => ((b+1).factorial:k)⁻¹ • z)
    apply Finset.sum_congr rfl
    intro π _
    exact congrArg (fun z : (E P →₀ k) => Grid.Sym.orientation k X π • z)
      (CF9_raw_chosen31 W o P _ w v hv)
  rw [cf9PointedRead31,DirectSum.toModule_lof]
  exact congrArg (fun z : (E P →₀ k) => z y) e

/-- No input choice on the selected palette is a separate hypothesis. -/
theorem CF9_chosen_ground_representatives31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    (P : Palette k I) {b : ℕ} (X : Fin (b+1) → Weight.Key I) (w : List (E P)) :
    ∃ v : Fin w.length → List I, (∀ i, Unary.wedge k (v i) = ((w.get i).1 : Exterior k I)) ∧
      ∀ y : E P, cf9PointedRead31 W o P w y
        (DirectSum.lof k ℕ (fun r => Grid.Sym.Power.Inv k I (r+1)) b (polarized k X)) =
        (P.basic.repr (CF9_value_on_norm31 W o X (fun i => (w.get i).2) v)) y := by
  choose v hv using fun i : Fin w.length => P.word (w.get i).1.property
  exact ⟨v,hv,CF9_pointed_monomial_coefficient31 W o P X w v hv⟩

/-- The affine reader of the vacuum really is multiplication of the two
physical ground functions, before any choice of a coordinate of the output. -/
theorem CF9_chosen_ground_unit31 (P : Palette k I) (x y : E P) (a b : List I)
    (ha : Unary.wedge k a = (x.1 : Exterior k I)) (hb : Unary.wedge k b = (y.1 : Exterior k I)) :
    Unsuspend.μ P [x,y] =
    P.basic.repr ((period k x.2 • Unary.wedge k a) * (period k y.2 • Unary.wedge k b)) := by
  change P.basic.repr (P.basic x * P.basic y) = _
  rw [(CF9_ground_chart31 P _ _ ha).1,(CF9_ground_chart31 P _ _ hb).1]

/-- The exclusion of a negative output on the physical polynomial chart
uses a verified support theorem, not equality with a hypothetical CF map. -/
theorem CF9_chosen_negative_output31 {K : Type} [Field K] [LinearOrder K] (A : Star.Analytic K k)
    (W : (b m : ℕ) → Top b m → k) (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = W b m s)
    (o : Weight.Labels I) (P : Palette k I) (a : Weight.Key I) (l : List (Weight.Key I))
    (hx : ∀ x ∈ a::l, 0 ≤ x.r) (w : List (E P)) (hw : ∀ x ∈ w, 0 ≤ x.2)
    (v : Fin w.length → List I) (hv : ∀ i, Unary.wedge k (v i) = ((w.get i).1 : Exterior k I))
    (y : E P) (hy : y.2 < 0) :
    (P.basic.repr (CF9_value_on_norm31 W o (a::l).get (fun i => (w.get i).2) v)) y = 0 := by
  rw [← CF9_pointed_monomial_coefficient31 W o P (a::l).get w v hv y,
    cf9Pointed_original_component31 A W hm o P a l w y]
  by_contra h
  exact (not_le_of_gt hy)
    (NativePolynomialPost31.component_polynomial_word31 A o P (a::l) hx w hw y (Finsupp.mem_support_iff.mpr h))

#print axioms CF9_pointed_monomial_coefficient31
#print axioms CF9_basis_change_degree31
#print axioms CF9_chosen_ground_unit31
#print axioms CF9_chosen_negative_output31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end