import HigherReconstruction.PaperJoins.Sec085ExactHStarActionFromActualOldChains

/-! Take total H* on the original graded category and prove it is an
actual multiplicative functor. All arrow maps, grades and square on Hⁿ
are constructed before asking about the true distinguished triangles. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
universe u v w
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 750000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D] {f : O → U}
  (A : DG k C) (L : DG k D) (t : Chains.Map A.chain L.chain f)
  (span : ∀ X Y, DirectSum.IsInternal (C.space k X Y))

private theorem actualOldDGClassRepresentedByCycle85 {X Y : O} {n : ℤ} (z : C.space k X Y n) :
    ∃ a : A.chain.Cy X Y n, A.cohom X Y n (A.chain.cls X Y n a) = z := by
  obtain ⟨v,hv⟩ := (A.cohom X Y n).surjective z
  obtain ⟨a,ha⟩ := (At.boundaries (A.chain.raw.space k X Y) (A.chain.d X Y) n).mkQ_surjective v
  exact ⟨a,(congrArg (A.cohom X Y n) ha).trans hv⟩

theorem actualHStarTotalOnAllProducts85 {X Y Z : O}
    (x : C.Hom X Y) (y : C.Hom Y Z) :
    actualHStarTotalOfOriginalChain85 A L t span X Z (C.mul x y) =
      D.mul (actualHStarTotalOfOriginalChain85 A L t span X Y x)
        (actualHStarTotalOfOriginalChain85 A L t span Y Z y) := by
  refine actualChainsFiniteHomogeneousInduction85 (C.space k X Y) (span X Y)
    (fun a => ∀ b : C.Hom Y Z, actualHStarTotalOfOriginalChain85 A L t span X Z (C.mul a b) =
      D.mul (actualHStarTotalOfOriginalChain85 A L t span X Y a)
        (actualHStarTotalOfOriginalChain85 A L t span Y Z b)) ?_ ?_ ?_ x y
  · intro b
    simp only [C.zero_mul, map_zero, D.zero_mul]
  · intro i a b
    refine actualChainsFiniteHomogeneousInduction85 (C.space k Y Z) (span Y Z)
      (fun b => actualHStarTotalOfOriginalChain85 A L t span X Z (C.mul a.val b) =
        D.mul (actualHStarTotalOfOriginalChain85 A L t span X Y a.val)
          (actualHStarTotalOfOriginalChain85 A L t span Y Z b)) ?_ ?_ ?_ b
    · simp only [C.mul_zero,map_zero,D.mul_zero]
    · intro j z
      obtain ⟨p,hp⟩ := actualOldDGClassRepresentedByCycle85 A a
      obtain ⟨q,hq⟩ := actualOldDGClassRepresentedByCycle85 A z
      rw [← hp, ← hq]
      exact actualHStarTotalOnCycleProduct85 A L t span p q
    · intro s r hs hr
      simp only [C.mul_add,map_add,hs,hr,D.mul_add]
  · intro p q hp hq b
    simp only [C.add_mul,map_add,hp,hq,D.add_mul]

/-- This condition, unlike the raw cochain display flag, is mathematical.
It is on the induced action itself and the *three given* original arrows,
not an arbitrary functor, changes of cone object, or just exact Hom rows. -/
def actualGenuineTriangleLawOfOldChain85 : Prop :=
  ∀ {X Y Z : O} {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X},
    C.Triangle a b c → D.Triangle (actualHStarTotalOfOriginalChain85 A L t span X Y a)
      (actualHStarTotalOfOriginalChain85 A L t span Y Z b)
      (actualHStarTotalOfOriginalChain85 A L t span Z X c)

def actualExactHStarFunctorForcedByChain85 (htri : actualGenuineTriangleLawOfOldChain85 A L t span) :
    Functor C D f where
  map := (actualHStarTotalOfOriginalChain85 A L t span _ _).toAddMonoidHom
  grade := by
    intro X Y n a ha
    let z : C.space k X Y n := ⟨a,ha⟩
    obtain ⟨p,hp⟩ := (A.cohom X Y n).surjective z
    change actualHStarTotalOfOriginalChain85 A L t span X Y z.val ∈ D.W (f X) (f Y) n
    rw [← hp,actualHStarTotalOnClass85]
    exact (L.cohom (f X) (f Y) n (t.onH X Y n p)).property
  one X := actualHStarTotalOnUnit85 A L t span X
  mul x y := actualHStarTotalOnAllProducts85 A L t span x y
  tri := htri

def actualOldStrictFromChainsAndOriginalTriangleLaw85 (htri : actualGenuineTriangleLawOfOldChain85 A L t span) :
    DG.Strict A L (actualExactHStarFunctorForcedByChain85 A L t span htri) where
  actual := t
  square := actualHStarTotalOnClass85 A L t span

#print axioms actualHStarTotalOnAllProducts85
#print axioms actualExactHStarFunctorForcedByChain85
#print axioms actualOldStrictFromChainsAndOriginalTriangleLaw85
end HigherReconstruction.Periodic.Cat
end