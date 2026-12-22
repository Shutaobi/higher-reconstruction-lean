import HROriginalKMClosedVNilAllCech

/-! A literal lifting step for the same closed-fibre Čech cover:
a degree-one cochain already a difference modulo the localized
nil ideal is an ordinary difference. This is a statement about
the actual rings and their actual projections, not a replacement
definition of sheaf cohomology. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalFieldFibrePairs HROriginalKMClosedVSpecialization HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualUnreducedCechChartRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)
local instance actualUnreducedCechPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

structure ActualClosedFibreCechZero where
  v : ∀ r : Fin 5, ClosedVField K c i hi r
  sixth : originalSixFieldWhole K c i hi (residue c) none

structure ActualClosedFibreCechOne where
  vv : ∀ r t : Fin 5, r < t → originalSixFieldPair K c i hi (residue c) (some r) (some t)
  sixth : ∀ r : Fin 5, originalSixFieldPair K c i hi (residue c) (some r) none

def actualClosedFibreCechVV (s : ActualClosedFibreCechZero K c i hi) (r t : Fin 5) :
    originalSixFieldPair K c i hi (residue c) (some r) (some t) :=
  originalSixFieldPairSnd K c i hi (residue c) (some r) (some t) (s.v t) -
  originalSixFieldPairFst K c i hi (residue c) (some r) (some t) (s.v r)

def actualClosedFibreCechSixth (s : ActualClosedFibreCechZero K c i hi) (r : Fin 5) :
    originalSixFieldPair K c i hi (residue c) (some r) none :=
  originalSixFieldPairSnd K c i hi (residue c) (some r) none s.sixth -
  originalSixFieldPairFst K c i hi (residue c) (some r) none (s.v r)

def actualClosedFibreCechNilFirst (r : Fin 5) (b : Option (Fin 5)) :
    Ideal (originalSixFieldPair K c i hi (residue c) (some r) b) :=
  Ideal.span {originalSixFieldPairFst K c i hi (residue c) (some r) b (originalClosedVNilGenerator K c i hi r)}

def actualClosedFibreCechNilSecond (r t : Fin 5) :
    Ideal (originalSixFieldPair K c i hi (residue c) (some r) (some t)) :=
  Ideal.span {originalSixFieldPairSnd K c i hi (residue c) (some r) (some t) (originalClosedVNilGenerator K c i hi t)}

private theorem quotient_difference_mem {A : Type u} [CommRing A] (I : Ideal A) (x y : A)
    (h : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) : x-y ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,h,sub_self]

private theorem pair_difference_correct {A : Type u} [CommRing A] (a b x y z : A)
    (h : x-y = z-(a-b)) : (a+x)-(b+y)=z := by
  calc
    _ = (a-b)+(x-y) := by ring
    _ = _ := by rw [h]; ring

private theorem sixth_difference_correct {A : Type u} [CommRing A] (a b y z : A)
    (h : -y = z-(a-b)) : a-(b+y)=z := by
  calc
    _ = (a-b)+(-y) := by ring
    _ = _ := by rw [h]; ring

theorem actualClosedFibreCech_lift_difference
    (z : ActualClosedFibreCechOne K c i hi) (s : ActualClosedFibreCechZero K c i hi)
    (hL : ∀ r t (ht : r < t), Ideal.Quotient.mk (actualClosedFibreCechNilFirst K c i hi r (some t)) (z.vv r t ht) =
        Ideal.Quotient.mk (actualClosedFibreCechNilFirst K c i hi r (some t)) (actualClosedFibreCechVV K c i hi s r t))
    (hR : ∀ r t (ht : r < t), Ideal.Quotient.mk (actualClosedFibreCechNilSecond K c i hi r t) (z.vv r t ht) =
        Ideal.Quotient.mk (actualClosedFibreCechNilSecond K c i hi r t) (actualClosedFibreCechVV K c i hi s r t))
    (h6 : ∀ r, Ideal.Quotient.mk (actualClosedFibreCechNilFirst K c i hi r none) (z.sixth r) =
        Ideal.Quotient.mk (actualClosedFibreCechNilFirst K c i hi r none) (actualClosedFibreCechSixth K c i hi s r)) :
    ∃ w : ActualClosedFibreCechZero K c i hi,
      (∀ r t (ht : r < t), actualClosedFibreCechVV K c i hi w r t = z.vv r t ht) ∧
      (∀ r, actualClosedFibreCechSixth K c i hi w r = z.sixth r) := by
  let C : ClosedVNilCechOne K c i hi := {
    vv := fun r t h => z.vv r t h - actualClosedFibreCechVV K c i hi s r t
    sixth := fun r => z.sixth r - actualClosedFibreCechSixth K c i hi s r
    vv_mem := fun r t ht => quotient_difference_mem _ _ _ (hL r t ht)
    vv_mem_snd := fun r t ht => quotient_difference_mem _ _ _ (hR r t ht)
    sixth_mem := fun r => quotient_difference_mem _ _ _ (h6 r) }
  obtain ⟨n,_,hn,hn₆⟩ := closedVNilActualAllCechDifference_exact K c i hi C
  let w : ActualClosedFibreCechZero K c i hi := ⟨fun r => s.v r + n r,s.sixth⟩
  refine ⟨w,?_,?_⟩
  · intro r t ht
    let f := originalSixFieldPairFst K c i hi (residue c) (some r) (some t)
    let g := originalSixFieldPairSnd K c i hi (residue c) (some r) (some t)
    change g (s.v t+n t)-f (s.v r+n r)=_
    rw [g.map_add,f.map_add]
    have h : g (n t)-f (n r)=z.vv r t ht-(g (s.v t)-f (s.v r)) := hn r t ht
    exact pair_difference_correct _ _ _ _ _ h
  · intro r
    let f := originalSixFieldPairFst K c i hi (residue c) (some r) none
    let g := originalSixFieldPairSnd K c i hi (residue c) (some r) none
    change g s.sixth-f (s.v r+n r)=_
    rw [f.map_add]
    have h : -f (n r)= z.sixth r - (g s.sixth-f (s.v r)) := hn₆ r
    exact sixth_difference_correct _ _ _ _ h

#print axioms actualClosedFibreCech_lift_difference
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
