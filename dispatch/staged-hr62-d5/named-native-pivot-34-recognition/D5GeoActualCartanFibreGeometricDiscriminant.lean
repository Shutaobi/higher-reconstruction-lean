import D5GeoActualCartanFibreClosedResidue
import D5GeoActualCartanFibreDiscriminant
import HROriginalKMRegularLocalTransport

/-! Actual regularity, separately from the generic transverse A1 result.
External local input: the hypersurface Jacobian criterion at the rational
point on precisely K[X,Y,Z]/(H_b). The nonzero equation is proved in the
polynomial module. Mathematically, at its rational maximal ideal the
polynomial ambient is regular local and the three line derivatives read
the class of H_b in the cotangent space. The standard hypersurface
criterion follows from Stacks 00NQ and 00NR.

External closed-point input: Nullstellensatz (Stacks 00FV) on the same
finite-type affine hypersurface over an algebraically closed field,
in its scalar-preserving residue form. Nothing is asserted about points
rational over an arbitrary characteristic-zero field. The closed-point
definition gives the usual nonsingularity test on this Noetherian affine
scheme by Stacks 02IT. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable {K : Type u} [Field K]

def ActualCartanPrimeLocalRegular (b : Vec K) (p : Ideal (ActualCartanFibreRing b))
    (hp : p.IsPrime) : Prop :=
  letI : p.IsPrime := hp
  RegularLocalRingByDimension (Localization.AtPrime p)

def ActualCartanRationalLocalRegular (b : Vec K) (x y z : K)
    (h : MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) = 0) : Prop :=
  ActualCartanPrimeLocalRegular b (RingHom.ker (actualCartanFibrePointRead b x y z h))
    (RingHom.ker_isPrime (actualCartanFibrePointRead b x y z h))

def ActualCartanRationalJacobianCriterion (b : Vec K) : Prop :=
  ∀ (x y z : K) (h : MvPolynomial.eval (actualCartanFibrePoint x y z)
    (ActualCartanFibrePolynomial b) = 0), ActualCartanRationalLocalRegular b x y z h ↔
      ∃ j : Fin 3, actualCartanFibreAxisDerivative b j x y z ≠ 0

def ActualCartanFibreNonregularClosedPoint (b : Vec K) : Prop :=
  ∃ (p : Ideal (ActualCartanFibreRing b)) (hp : p.IsMaximal),
    ¬ ActualCartanPrimeLocalRegular b p hp.isPrime

theorem actualCartanFibreNonregularClosedPoint_iff_jacobian (b : Vec K)
    (hJac : ActualCartanRationalJacobianCriterion b)
    (hres : ∀ p : Ideal (ActualCartanFibreRing b), p.IsMaximal → ActualCartanClosedResidue b p) :
    ActualCartanFibreNonregularClosedPoint b ↔ ∃ x y z, ActualCartanFibreJacobianPoint b x y z := by
  classical
  constructor
  · rintro ⟨p, hp, hreg⟩
    obtain ⟨x, y, z, he, eq⟩ := actualCartanFibrePointRead_from_residue b p (hres p hp)
    subst p
    refine ⟨x, y, z, he, ?_⟩
    intro j
    by_contra hj
    exact hreg ((hJac x y z he).mpr ⟨j, hj⟩)
  · rintro ⟨x, y, z, he, hj⟩
    refine ⟨RingHom.ker (actualCartanFibrePointRead b x y z he),
      actualCartanFibrePointRead_ker_isMaximal b x y z he, ?_⟩
    intro hreg
    obtain ⟨j, hne⟩ := (hJac x y z he).mp hreg
    exact hne (hj j)

variable [CharZero K]

/-- The actual geometric closed-point discriminant, under the two
precisely named standard geometric inputs and the stated square root. -/
theorem actualCartanFibreNonregularClosedPoint_iff_mirror (b : Vec K)
    (hJac : ActualCartanRationalJacobianCriterion b)
    (hres : ∀ p : Ideal (ActualCartanFibreRing b), p.IsMaximal → ActualCartanClosedResidue b p)
    (hsquare : ∃ z : K, z^2 = -((familyG b).derivative.eval 0)) :
    ActualCartanFibreNonregularClosedPoint b ↔ Mirror b :=
  (actualCartanFibreNonregularClosedPoint_iff_jacobian b hJac hres).trans
    (actualCartanFibreJacobian_exists_iff_mirror b hsquare)

#print axioms actualCartanFibreNonregularClosedPoint_iff_jacobian
#print axioms actualCartanFibreNonregularClosedPoint_iff_mirror
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
