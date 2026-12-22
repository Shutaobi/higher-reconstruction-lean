import D5ActualSameBundleDualGlobalMarkedRead
import D5ActualGlobalEndAlgebraScalar

/-! Promote the actual same-bundle global bijection to End^op as a
ring equivalence. Both directions are detected on the actual
nonempty zero slots, where the opposite orientation is already proved. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u v
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T N : X.Modules}
  {B : Type u} [CommRing B]

private def actualRingHom_of_faithful_reads {A C : Type u} [Ring A] [Ring C]
    {I : Type v} {E : I → Type u} [∀ s, Ring (E s)]
    (pA : ∀ s, A →+* E s) (pC : ∀ s, C →+* E s)
    (sep : ∀ x y : C, (∀ s, pC s x = pC s y) → x = y) (f : A → C)
    (reads : ∀ s x, pC s (f x) = pA s x) : A →+* C where
  toFun := f
  map_zero' := sep _ _ (fun s => (reads s 0).trans ((pA s).map_zero.trans (pC s).map_zero.symm))
  map_one' := sep _ _ (fun s => (reads s 1).trans ((pA s).map_one.trans (pC s).map_one.symm))
  map_add' x y := sep _ _ (fun s => (reads s (x + y)).trans (((pA s).map_add x y).trans
    ((congrArg₂ (· + ·) (reads s x).symm (reads s y).symm).trans ((pC s).map_add (f x) (f y)).symm)))
  map_mul' x y := sep _ _ (fun s => (reads s (x * y)).trans (((pA s).map_mul x y).trans
    ((congrArg₂ (· * ·) (reads s x).symm (reads s y).symm).trans ((pC s).map_mul (f x) (f y)).symm)))

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces U N)
  (a : B →+* chartRing (⊤ : X.Opens)) (D : NativeActualDualCechFrame U T N)
  (cover : (⨆ i, U i) = ⊤)
  (overlapN : ∀ s t : Intersection m 0,
    NativeOriginalAtlasOverlapData N (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t))

private def sameActualBundleDualGlobalToSlot (s : Intersection m 0) :
    (End T)ᵐᵒᵖ →+* NativeActualCechEndSlot U N s.val := by
  let W := nativeActualCechZeroOpen U s
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
  let r : End T →+* NativeActualEndOnOpen T W := (nativeActualGlobalEnd_evalAlg a W T).toRingHom
  let v : (End T)ᵐᵒᵖ →+* (NativeActualEndOnOpen T W)ᵐᵒᵖ :=
    { toFun := fun f => MulOpposite.op (r f.unop)
      map_zero' := congrArg MulOpposite.op r.map_zero
      map_one' := congrArg MulOpposite.op r.map_one
      map_add' := fun f g => congrArg MulOpposite.op (r.map_add f.unop g.unop)
      map_mul' := fun f g => congrArg MulOpposite.op (r.map_mul g.unop f.unop) }
  have hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  exact (P.actualFace_dualChartEnd s.val hs (D.atFace s.val hs)).toRingEquiv.toRingHom.comp v

def sameActualBundleDualGlobalRingHom : (End T)ᵐᵒᵖ →+* End N := by
  letI : Algebra B (End N) := nativeActualGlobalEndBaseAlgebra a N
  let pC (s : Intersection m 0) : End N →+* NativeActualCechEndSlot U N s.val := by
    letI : Algebra B (NativeActualEndOnOpen N (nativeActualCechZeroOpen U s)) :=
      nativeActualEndOnOpenBaseAlgebra a (nativeActualCechZeroOpen U s) N
    exact (nativeActualGlobalEnd_evalAlg a (nativeActualCechZeroOpen U s) N).toRingHom
  exact actualRingHom_of_faithful_reads (P.sameActualBundleDualGlobalToSlot a D) pC
    (fun x y h => Q.originalEntry_injective a cover overlapN (funext fun s => by
      change pC s x = pC s y
      exact h s))
    (fun x => P.sameActualBundleDualGlobalEnd Q a D cover overlapN x.unop)
    (fun s f => by
      have hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
      change evalLinear (nativeActualCechZeroOpen U s) N
          (P.sameActualBundleDualGlobalEnd Q a D cover overlapN f.unop) =
        P.actualFace_dualChartEnd s.val hs (D.atFace s.val hs)
          (MulOpposite.op (evalLinear (nativeActualCechZeroOpen U s) T f.unop))
      exact P.sameActualBundleDualGlobalEnd_reads_actualZeroSlot Q a D cover overlapN f.unop s)

def sameActualBundleDualGlobalRingEquiv
    (overlapT : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    (End T)ᵐᵒᵖ ≃+* End N := by
  let un : (End T)ᵐᵒᵖ → End T := MulOpposite.unop
  have hUn : Function.Bijective un :=
    ⟨MulOpposite.unop_injective, fun x => ⟨MulOpposite.op x, rfl⟩⟩
  exact RingEquiv.ofBijective (P.sameActualBundleDualGlobalRingHom Q a D cover overlapN)
    ((P.sameActualBundleDualGlobalEnd_bijective Q a D cover overlapN overlapT).comp hUn)

#print axioms sameActualBundleDualGlobalRingHom
#print axioms sameActualBundleDualGlobalRingEquiv
end NativeActualCechLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
