import HigherReconstruction.DiagonalBRTVFoldPointLowTateComplex31

/-! The exact comparison step: a low Tate primitive removes the low
coordinates of a primitive in the real periodic Fold complex. It
leaves a primitive in the high subcomplex for the same original word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

/-- The unfilled local task: exactness in strictly negative degree in
the actual low Tate quotient of the actual Fold complex. Its boundary
is written in fixed degree n to avoid dependent integer transports. -/
def PointLowTateExactNegative31 : Prop :=
  ∀ (n : ℤ) (_ : n<0) (x : pointLowTateTerm31 (R:=R) hb n),
    pointLowTateCut31 hb (n+1) (pointParityD31 s hb x.val) = 0 →
      ∃ y : pointLowTateTerm31 (R:=R) hb (n-1), pointLowTateCut31 hb n (pointParityD31 s hb y.val) = x.val

omit [Algebra k R] in
theorem pointHighTailFull31 (n : ℤ) (x : PointParityRows31 hb → R)
    (hx : x ∈ pointHighTailTerm31 (R:=R) hb n) : pointFullFoldRow31 hb n x := by
  intro i hi
  exact hx i (by intro h; cases i <;> exact hi ⟨h.1,h.2.1⟩)

theorem pointFullFoldPrimitive31 (hF : F ≠ 0) (n : ℤ) (hn : n≤0)
    (x : PointParityRows31 hb → R) (hx : pointFullFoldRow31 hb n x)
    (hcx : pointParityD31 s hb x=0) :
    ∃ y : PointParityRows31 hb → R,
      pointFullFoldRow31 hb (n-1) y ∧ pointParityD31 s hb y=x := by
  by_cases h : n%2=0
  · have hxₒ : ∀ i : Fold.Row (point hb) (-1), x (Sum.inr i)=0 :=
      fun j => hx (Sum.inr j) (fun hh => hh.2 h)
    have hcycle : foldReducedDZero31 s (point hb) (fun j => x (Sum.inl j))=0 := by
      funext i
      exact congrFun hcx (Sum.inr i)
    obtain ⟨v,hv⟩ := foldReducedEvenExact31 s (point hb) hF _ hcycle
    refine ⟨Sum.elim 0 v, ?_, ?_⟩
    · intro i hi
      cases i with
      | inl j => rfl
      | inr j => exact (hi ⟨by omega, by omega⟩).elim
    · funext i
      cases i with
      | inl j => exact congrFun hv j
      | inr j =>
        change foldReducedDZero31 s (point hb) 0 j = x (Sum.inr j)
        rw [map_zero, Pi.zero_apply, hxₒ]
  · have hxₑ : ∀ i : Fold.Row (point hb) 0, x (Sum.inl i)=0 :=
      fun j => hx (Sum.inl j) (fun hh => h hh.2)
    have hcycle : foldReducedDOne31 s (point hb) (fun j => x (Sum.inr j))=0 := by
      funext i
      exact congrFun hcx (Sum.inl i)
    obtain ⟨v,hv⟩ := foldReducedOddExact31 s (point hb) hF _ hcycle
    refine ⟨Sum.elim v 0, ?_, ?_⟩
    · intro i hi
      cases i with
      | inl j => exact (hi ⟨by omega, by omega⟩).elim
      | inr j => rfl
    · funext i
      cases i with
      | inl j =>
        change foldReducedDOne31 s (point hb) 0 j = x (Sum.inl j)
        rw [map_zero, Pi.zero_apply, hxₑ]
      | inr j => exact congrFun hv j

theorem pointHighTailPrimitive_of_lowExact31 (hlow : PointLowTateExactNegative31 s hb)
    (n : ℤ) (hn : n≤0) (x : pointHighTailTerm31 (R:=R) hb n)
    (hy : ∃ y : PointParityRows31 hb → R,
      pointFullFoldRow31 hb (n-1) y ∧ pointParityD31 s hb y=x.val) :
    ∃ z : pointHighTailTerm31 (R:=R) hb (n-1), pointParityD31 s hb z.val=x.val := by
  obtain ⟨y,hyf,hyd⟩ := hy
  have e : n-1+1=n := by omega
  have hcy : pointLowTateCut31 hb (n-1+1) (pointParityD31 s hb (pointLowTateCut31 hb (n-1) y)) = 0 := by
    rw [pointLowTateCut31_comm s hb (n-1) y hyf, e, hyd, pointLowTateCut31_kills_high hb n x.val x.property]
  obtain ⟨z,hz⟩ := hlow (n-1) (by omega)
    ⟨pointLowTateCut31 hb (n-1) y, pointLowTateCut31_mem hb (n-1) y⟩ hcy
  have hnom : (n-1)-1+1=n-1 := by omega
  have hzd := pointParityD31_full s hb ((n-1)-1) (by omega) z.val
    (pointLowTate_full_of_mem31 hb ((n-1)-1) z.val z.property)
  rw [hnom] at hzd
  have hw : pointFullFoldRow31 hb (n-1) (y-pointParityD31 s hb z.val) := by
    intro i hi
    change y i - (pointParityD31 s hb z.val) i = 0
    rw [hyf i hi, hzd i hi, sub_zero]
  have hcut : pointLowTateCut31 hb (n-1) (y-pointParityD31 s hb z.val)=0 := by
    change pointLowTateCut31 hb (n-1) (pointParityD31 s hb z.val) =
      pointLowTateCut31 hb (n-1) y at hz
    rw [map_sub, hz, sub_self]
  have hhigh := pointLowTate_remainder_high31 hb (n-1) _ hw
  rw [hcut, sub_zero] at hhigh
  refine ⟨⟨y-pointParityD31 s hb z.val,hhigh⟩,?_⟩
  change pointParityD31 s hb (y-pointParityD31 s hb z.val)=x.val
  rw [map_sub, hyd, pointParityD31_square s hb, sub_zero]

theorem pointHighTailExactNegative_of_lowExact31 (hlow : PointLowTateExactNegative31 s hb)
    (hF : F ≠ 0) (n : ℤ) (hn : n<0) (x : pointHighTailTerm31 (R:=R) hb n)
    (hx : pointParityD31 s hb x.val=0) :
    ∃ z : pointHighTailTerm31 (R:=R) hb (n-1), pointParityD31 s hb z.val=x.val :=
  pointHighTailPrimitive_of_lowExact31 s hb hlow n hn.le x
    (pointFullFoldPrimitive31 s hb hF n hn.le x.val (pointHighTailFull31 hb n x.val x.property) hx)

#print axioms pointHighTailFull31
#print axioms pointFullFoldPrimitive31
#print axioms pointHighTailPrimitive_of_lowExact31
#print axioms pointHighTailExactNegative_of_lowExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
