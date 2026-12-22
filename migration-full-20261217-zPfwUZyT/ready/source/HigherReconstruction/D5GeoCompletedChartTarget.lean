import HigherReconstruction.D5GeoCompletedChartFamilies

/-! The affine target itself is the base change of the universal
marked D₅ hypersurface. This also supplies the family condition on a
module on any original chart by restriction of scalars. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open MvPolynomial (X C)
open scoped TensorProduct
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 7000
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K]

abbrev universalIdeal (K : Type u) [Field K] := Ideal.span ({universalH K} : Set (Ambient K))
abbrev Total (K : Type u) [Field K] := Ambient K ⧸ universalIdeal K

theorem universal_zero (K : Type u) [Field K] :
    algebraMap (Ambient K) (Total K) (universalH K) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem on_target (N : Type u) [AddCommGroup N] [Module (Ambient K) N]
    [Module (Total K) N] [IsScalarTower (Ambient K) (Total K) N] : OnFamily (K:=K) N := by
  intro n
  rw [← IsScalarTower.algebraMap_smul (Total K) (universalH K),universal_zero,zero_smul]

#print axioms on_target

theorem arc_equation (c : K) : arc c (universalH K) = 0 := by
  have coords : arc c ∘ C ∘ (X : Fin 5 → Cartan K) =
      (Ideal.Quotient.mk (equation c)) ∘ (C.comp (parameter c)) ∘ X :=
    funext (fun i => arc_C c (X i))
  rw [universalH,map_H,coords,arc_X,arc_X,arc_X,←map_H,on_equation]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

#print axioms arc_equation

def toDisk (c : K) : Total K →+* Surface c :=
  Ideal.Quotient.lift (universalIdeal K) (arc c) (by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul,arc_equation,zero_mul])

theorem toDisk_mk (c : K) (p : Ambient K) :
    toDisk c (Ideal.Quotient.mk _ p) = arc c p := rfl

section
variable {P Q A W : Type u} [CommRing P] [CommRing Q] [CommRing A] [CommRing W]
    [Algebra P Q] [Algebra P A] [Algebra A W]

private def extendTarget (g : Q →+* W)
    (h : ∀ a, g (algebraMap P Q a) = algebraMap A W (algebraMap P A a)) :
    A ⊗[P] Q →ₐ[A] W := by
  letI : Algebra P W := ((algebraMap A W).comp (algebraMap P A)).toAlgebra
  letI : IsScalarTower P A W := IsScalarTower.of_algebraMap_eq (R:=P) (S:=A) (A:=W) (fun _ => rfl)
  let k : Q →ₐ[P] W := { toRingHom := g, commutes' := h }
  exact Algebra.TensorProduct.lift (Algebra.ofId A W) k (fun a _ => Algebra.commutes a _)

private theorem extendTarget_tmul (g : Q →+* W)
    (h : ∀ a, g (algebraMap P Q a) = algebraMap A W (algebraMap P A a)) (a : A) (x : Q) :
    extendTarget (P:=P) (A:=A) g h (a ⊗ₜ[P] x) = algebraMap A W a * g x := rfl
end

variable [Algebra (Cartan K) (Base K)] (c : K)
    (mark : algebraMap (Cartan K) (Base K) = parameter c)
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "G" => (O ⊗[B] Total K)

def foldTarget (mark : algebraMap B O = parameter c) : G →ₐ[O] D :=
  extendTarget (P:=B) (A:=O) (toDisk c) (fun a => by
    change arc c (C a) = algebraMap O D (algebraMap B O a)
    rw [mark,arc_C])

theorem foldTarget_tmul (a : O) (x : Total K) :
    foldTarget c mark (a ⊗ₜ[B] x) = algebraMap O D a * toDisk c x := by
  rw [foldTarget,extendTarget_tmul]

variable [CharZero K]

def splitTarget : D →ₐ[O] G := by
  letI := familyAlgebra c mark (on_target (K:=K) (Total K))
  letI := familyTower c mark (on_target (K:=K) (Total K))
  exact IsScalarTower.toAlgHom O D G

theorem splitTarget_arc (u : Ambient K) :
    splitTarget c mark (arc c u) = (1:O) ⊗ₜ[B] (Ideal.Quotient.mk (universalIdeal K) u) := by
  let h := on_target (K:=K) (Total K)
  letI := familyAlgebra c mark h
  letI := familyTower c mark h
  have act := on_original c mark (familyCoordinates c mark h) u (1:Total K)
  change arc c u • ((1:O) ⊗ₜ[B] (1:Total K)) = (1:O) ⊗ₜ[B] (u • (1:Total K)) at act
  change algebraMap D G (arc c u) = _
  rw [Algebra.algebraMap_eq_smul_one,Algebra.TensorProduct.one_def,act,
    ← Algebra.algebraMap_eq_smul_one]
  rfl

#print axioms splitTarget_arc

theorem fold_split (d : D) : foldTarget c mark (splitTarget c mark d) = d := by
  apply span_arc c (fun t => foldTarget c mark (splitTarget c mark t) = t)
  · intro a
    rw [AlgHom.commutes,AlgHom.commutes]
  · intro u
    rw [splitTarget_arc,foldTarget_tmul,toDisk_mk,map_one,one_mul]
  · intro d e hd he
    rw [map_add,map_add,hd,he]
  · intro d e hd he
    rw [map_mul,map_mul,hd,he]

theorem split_fold (x : G) : splitTarget c mark (foldTarget c mark x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul a b =>
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [foldTarget_tmul,toDisk_mk,map_mul,AlgHom.commutes,splitTarget_arc]
    change ((a ⊗ₜ[B] (1:Total K)) * ((1:O) ⊗ₜ[B] Ideal.Quotient.mk _ p)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

def target : G ≃ₐ[O] D :=
  AlgEquiv.ofAlgHom (foldTarget c mark) (splitTarget c mark)
    (AlgHom.ext (fold_split c mark)) (AlgHom.ext (split_fold c mark))

#print axioms target
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
