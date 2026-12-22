import HigherReconstruction.DiagonalBRTVLiteralCokerBoundary31

/-! Quotienting the actual odd parity module by the specified equation
gives the finite R-coordinate module on exactly its odd labels. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev oddGood31 (Q : Z2.Label F) (i : Q.down.size.idx) : Prop :=
  2*((-1+Q.down.size.w i)/2) = -1+Q.down.size.w i

abbrev OddFibreIndex31 (Q : Z2.Label F) := {i : Q.down.size.idx // oddGood31 Q i}

def literalOddExtend31 (Q : Z2.Label F) (x : OddFibreIndex31 Q → P k I) :
    Q.down.size.part (P k I) (-1) :=
  ⟨fun i => if h : oddGood31 Q i then x ⟨i,h⟩ else 0,fun _ h => dif_neg h⟩

def literalOddPiProjection31 (Q : Z2.Label F) :
    letI : Module (P k I) R := Module.compHom R s.π.toRingHom
    Q.down.size.part (P k I) (-1) →ₗ[P k I] (OddFibreIndex31 Q → R) := by
  letI : Module (P k I) R := Module.compHom R s.π.toRingHom
  refine
    { toFun := fun x i => s.π (x.val i.val)
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    funext i
    change s.π (x.val i.val + y.val i.val) = s.π (x.val i.val) + s.π (y.val i.val)
    exact map_add _ _ _
  · intro a x
    funext i
    change s.π (a*x.val i.val) = s.π a * s.π (x.val i.val)
    exact map_mul _ _ _

theorem literalOddPiProjection_surj31 (Q : Z2.Label F) :
    Function.Surjective (literalOddPiProjection31 s Q) := by
  intro x
  choose y hy using (fun i : OddFibreIndex31 Q => s.onto (x i))
  refine ⟨literalOddExtend31 Q y,?_⟩
  funext i
  change s.π ((literalOddExtend31 Q y).val i.val) = x i
  rw [show (literalOddExtend31 Q y).val i.val = y i from dif_pos i.property]
  exact hy i

theorem literalOddPiProjection_kernel31 (Q : Z2.Label F) :
    letI : Module (P k I) R := Module.compHom R s.π.toRingHom
    LinearMap.ker (literalOddPiProjection31 s Q) = Z2.oddEquationRange31 Q := by
  letI : Module (P k I) R := Module.compHom R s.π.toRingHom
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    have hx' : literalOddPiProjection31 s Q x = 0 := (LinearMap.mem_ker).mp hx
    have h (i : OddFibreIndex31 Q) : ∃ y, x.val i.val = F*y := by
      have hi : s.π (x.val i.val) = 0 := congrFun hx' i
      exact Ideal.mem_span_singleton.mp ((s.eq_zero _).mp hi)
    choose v hv using h
    let z := literalOddExtend31 Q v
    refine ⟨z,?_⟩
    apply Subtype.ext
    funext i
    change F*z.val i = x.val i
    by_cases hi : oddGood31 Q i
    · rw [show z.val i = v ⟨i,hi⟩ from dif_pos hi]
      exact (hv ⟨i,hi⟩).symm
    · rw [show z.val i = 0 from dif_neg hi,x.property i hi,mul_zero]
  · rintro ⟨y,rfl⟩
    apply (LinearMap.mem_ker).mpr
    funext i
    change s.π (F*y.val i.val) = 0
    rw [map_mul,s.kill,zero_mul]

def literalOddFibreCoh31 (Q : Z2.Label F) : Coh R where
  M := Z2.oddFibre31 Q
  mod := s.descend (Z2.oddFibre_killed31 Q)
  finite := by
    letI : Module.Finite (P k I) (Q.down.size.part (P k I) (-1)) := Q.down.finite (-1)
    letI : Module.Finite (P k I) (Z2.oddFibre31 Q) :=
      Module.Finite.of_surjective (Z2.oddEquationRange31 Q).mkQ (Submodule.mkQ_surjective _)
    exact s.finite_descend (Z2.oddFibre_killed31 Q)

def literalOddFibreIso31 (Q : Z2.Label F) :
    (literalOddFibreCoh31 s Q).M ≃ₗ[R] (OddFibreIndex31 Q → R) := by
  letI : Module (P k I) R := Module.compHom R s.π.toRingHom
  let g : Z2.oddFibre31 Q →ₗ[P k I] (OddFibreIndex31 Q → R) :=
    (Z2.oddEquationRange31 Q).liftQ (literalOddPiProjection31 s Q) (by
      rw [literalOddPiProjection_kernel31 s Q])
  have hg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_zero g).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (Z2.oddEquationRange31 Q).mkQ_surjective x
      have hy : y ∈ LinearMap.ker (literalOddPiProjection31 s Q) := (LinearMap.mem_ker).mpr hx
      rw [literalOddPiProjection_kernel31] at hy
      exact (Submodule.Quotient.mk_eq_zero _).mpr hy
    · intro x
      obtain ⟨y,hy⟩ := literalOddPiProjection_surj31 s Q x
      exact ⟨(Z2.oddEquationRange31 Q).mkQ y,hy⟩
  let h : (literalOddFibreCoh31 s Q).M →ₗ[R] (OddFibreIndex31 Q → R) :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro r x
        obtain ⟨a,rfl⟩ := s.onto r
        change g (s.act (s.π a) x) = (s.π a) • g x
        rw [s.act_eq (Z2.oddFibre_killed31 Q) a x]
        exact g.map_smul a x }
  exact LinearEquiv.ofBijective h hg

theorem literalOddFibre_free31 (Q : Z2.Label F) :
    Module.Free R (literalOddFibreCoh31 s Q).M := by
  classical
  exact Module.Free.of_basis ((Pi.basisFun R (OddFibreIndex31 Q)).map (literalOddFibreIso31 s Q).symm)

#print axioms literalOddPiProjection31
#print axioms literalOddPiProjection_surj31
#print axioms literalOddPiProjection_kernel31
#print axioms literalOddFibreCoh31
#print axioms literalOddFibreIso31
#print axioms literalOddFibre_free31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
