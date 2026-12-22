import HigherReconstruction.DiagonalSignedChooseFrameBasis31

/-! Encode the original differential and product into the homogeneous
letters of the arbitrary actual algebra; literal homogeneous readbacks. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
open BarTriangular
universe u v
variable {k : Type u} [Field k]
variable (U : DiagonalDGA.Algebra.{u,max u v} k)
variable {p q n : ℤ}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000

def rawD31 : Carrier31 U →ₗ[k] Carrier31 U :=
  Finsupp.linearCombination k (fun i : BasisIndex31 U =>
    encode31 U (i.1+1) (U.c.d i.1 (basis31 U i.1 i.2)))

def rawM31 : Carrier31 U →ₗ[k] Carrier31 U →ₗ[k] Carrier31 U :=
  Finsupp.linearCombination k (fun i : BasisIndex31 U =>
    Finsupp.linearCombination k (fun j : BasisIndex31 U =>
      encode31 U (i.1+j.1) (U.m rfl (basis31 U i.1 i.2) (basis31 U j.1 j.2))))

theorem rawD31_basis (i : BasisIndex31 U) :
    rawD31 U (Finsupp.single i 1) = encode31 U (i.1+1) (U.c.d i.1 (basis31 U i.1 i.2)) := by
  rw [rawD31,Finsupp.linearCombination_single,one_smul]

theorem rawM31_basis (i j : BasisIndex31 U) :
    rawM31 U (Finsupp.single i 1) (Finsupp.single j 1) =
      encode31 U (i.1+j.1) (U.m rfl (basis31 U i.1 i.2) (basis31 U j.1 j.2)) := by
  rw [rawM31,Finsupp.linearCombination_single,one_smul,Finsupp.linearCombination_single,one_smul]

theorem rawD31_encode (x : U.c.X p) : rawD31 U (encode31 U p x) = encode31 U (p+1) (U.c.d p x) := by
  let f := (rawD31 U).comp (encode31 U p)
  let g := (encode31 U (p+1)).comp (U.c.d p)
  have h : f=g := by
    apply (basis31 U p).ext
    intro i
    change rawD31 U (encode31 U p (basis31 U p i)) = encode31 U (p+1) (U.c.d p (basis31 U p i))
    rw [encode31_basis, rawD31_basis]
  exact DFunLike.congr_fun h x

theorem rawM31_encode (x : U.c.X p) (y : U.c.X q) :
    rawM31 U (encode31 U p x) (encode31 U q y) = encode31 U (p+q) (U.m rfl x y) := by
  let f := ((rawM31 U).flip (encode31 U q y)).comp (encode31 U p)
  let g := (encode31 U (p+q)).comp ((U.m (rfl : p+q=p+q)).flip y)
  have h : f=g := by
    apply (basis31 U p).ext
    intro i
    let X := basis31 U p i
    let f₁ := (rawM31 U (encode31 U p X)).comp (encode31 U q)
    let g₁ := (encode31 U (p+q)).comp (U.m (rfl : p+q=p+q) X)
    have h₁ : f₁=g₁ := by
      apply (basis31 U q).ext
      intro j
      change rawM31 U (encode31 U p (basis31 U p i)) (encode31 U q (basis31 U q j)) =
        encode31 U (p+q) (U.m rfl (basis31 U p i) (basis31 U q j))
      rw [encode31_basis,encode31_basis,rawM31_basis]
    exact DFunLike.congr_fun h₁ y
  exact DFunLike.congr_fun h x

theorem rawM31_encode_eq (e : p+q=n) (x : U.c.X p) (y : U.c.X q) :
    rawM31 U (encode31 U p x) (encode31 U q y) = encode31 U n (U.m e x y) := by
  subst n
  exact rawM31_encode U x y

theorem rawD31_degree (i a : BasisIndex31 U)
    (h : a ∈ (rawD31 U (Finsupp.single i 1)).support) : grade31 U a = grade31 U i + 1 := by
  rw [rawD31_basis] at h
  have he := encode31_support U _ _ h
  change a.1-1=i.1-1+1
  omega

theorem rawM31_degree (i j a : BasisIndex31 U)
    (h : a ∈ (rawM31 U (Finsupp.single i 1) (Finsupp.single j 1)).support) :
    grade31 U a = grade31 U i + grade31 U j + 1 := by
  rw [rawM31_basis] at h
  have he := encode31_support U _ _ h
  change a.1-1=(i.1-1)+(j.1-1)+1
  omega

#print axioms rawD31_basis
#print axioms rawM31_basis
#print axioms rawD31_encode
#print axioms rawM31_encode_eq
#print axioms rawD31_degree
#print axioms rawM31_degree
end HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
end
