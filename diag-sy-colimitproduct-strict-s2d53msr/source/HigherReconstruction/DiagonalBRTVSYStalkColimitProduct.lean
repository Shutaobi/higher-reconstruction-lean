import HigherReconstruction.DiagonalBRTVSYStalkGenericLimit

/-!
# Chen--Wang's degree-zero product on the actual module colimit

Common-stage composition is compatible with the exact degree-zero
transitions. To descend the binary operation, use Mathlib's explicit
linear equivalence between the existing module colimit and the set
colimit of the *same* diagram, not a replacement input. The p+q
formula is the literal finite-stalk specialization of (7.1) and §9.
No product on cycles or homology is claimed here.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ColimitProduct

open GenericDiagram (ZeroRows shiftZero)
open GenericLimit (ZeroLimit jZero)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

abbrev zeroRise (M N : Coh R) :=
  GenericDiagram.rise k (shiftZero k M N)

theorem rise_self (M N : Coh R) (p : ℕ) (x : ZeroRows k M N p) :
    zeroRise k M N p p le_rfl x = x :=
  GenericDiagram.along_self k (shiftZero k M N) p x

theorem rise_succ (M N : Coh R) {p j : ℕ} (h : p ≤ j) (x : ZeroRows k M N p) :
    zeroRise k M N p (j+1) (Nat.le.step h) x =
      shiftZero k M N j (zeroRise k M N p j h x) :=
  GenericDiagram.along_succ k (shiftZero k M N) h x

instance directedZero (M N : Coh R) :
    DirectedSystem (ZeroRows k M N) ((zeroRise k M N) · · ·) where
  map_self := by
    intro i x
    exact rise_self k M N i x
  map_map := by
    intro l j i h₁ h₂ x
    exact GenericDiagram.rise_comp k (shiftZero k M N) h₁ h₂ x

theorem rise_ident (M : Coh R) {p j : ℕ} (h : p ≤ j) :
    zeroRise k M M p j h (LinearMap.id : ZeroRows k M M p) = LinearMap.id := by
  induction h with
  | refl => exact rise_self k M M _ _
  | step h ih =>
      rw [rise_succ k M M h, ih]
      exact transition_id k (M:=M) _

theorem rise_compose (M N T : Coh R) {p j : ℕ} (h : p ≤ j)
    (f : ZeroRows k M N p) (g : ZeroRows k N T p) :
    zeroRise k M T p j h (g.comp f) =
      (zeroRise k N T p j h g).comp (zeroRise k M N p j h f) := by
  induction h with
  | refl => simp only [rise_self]
  | step h ih =>
      rw [rise_succ k M T h, rise_succ k N T h, rise_succ k M N h, ih]
      exact transition_comp k (M:=M) (N:=N) (T:=T) _ _ _

abbrev FamilyLimit (M N : Coh R) := _root_.DirectLimit (ZeroRows k M N) (zeroRise k M N)

def family (M N : Coh R) : ZeroLimit k M N ≃ₗ[k] FamilyLimit k M N :=
  Module.DirectLimit.linearEquiv (ZeroRows k M N) (zeroRise k M N)

theorem family_of (M N : Coh R) (p : ℕ) (x : ZeroRows k M N p) :
    family k M N (jZero k M N p x) = ⟦⟨p,x⟩⟧ :=
  Module.DirectLimit.linearEquiv_of (G:=ZeroRows k M N) (f:=zeroRise k M N)

theorem family_inverse_of (M N : Coh R) (p : ℕ) (x : ZeroRows k M N p) :
    (family k M N).symm ⟦⟨p,x⟩⟧ = jZero k M N p x :=
  Module.DirectLimit.linearEquiv_symm_mk (G:=ZeroRows k M N) (f:=zeroRise k M N)

def multiply (M N T : Coh R) : ZeroLimit k N T → ZeroLimit k M N → ZeroLimit k M T :=
  fun y x => (family k M T).symm
    (_root_.DirectLimit.map₂ (zeroRise k N T) (zeroRise k M N) (zeroRise k M T)
      (fun _ g f => g.comp f) (fun _ _ h g f => rise_compose k M N T h f g)
      (family k N T y) (family k M N x))

theorem multiply_common (M N T : Coh R) {p q : ℕ}
    (f : ZeroRows k M N p) (g : ZeroRows k N T q) (j : ℕ) (hp : p ≤ j) (hq : q ≤ j) :
    multiply k M N T (jZero k N T q g) (jZero k M N p f) =
      jZero k M T j ((zeroRise k N T q j hq g).comp (zeroRise k M N p j hp f)) := by
  unfold multiply
  rw [family_of, family_of]
  calc
    _ = (family k M T).symm ⟦⟨j,
        (zeroRise k N T q j hq g).comp (zeroRise k M N p j hp f)⟩⟧ :=
      congrArg (fun z : FamilyLimit k M T => (family k M T).symm z)
        (_root_.DirectLimit.map₂_def₂ (zeroRise k N T) (zeroRise k M N) (zeroRise k M T)
          (fun _ b a => b.comp a) (fun _ _ h b a => rise_compose k M N T h a b) ⟨q,g⟩ ⟨p,f⟩ j hq hp)
    _ = _ := family_inverse_of k M T j _

/-- The genuine p+q product; the two iterates are exactly the respective
left tensor insertions in total degree zero. -/
theorem multiply_sum (M N T : Coh R) {p q : ℕ}
    (f : ZeroRows k M N p) (g : ZeroRows k N T q) :
    multiply k M N T (jZero k N T q g) (jZero k M N p f) =
      jZero k M T (p+q)
        ((zeroRise k N T q (p+q) (by omega) g).comp
          (zeroRise k M N p (p+q) (by omega) f)) :=
  multiply_common k M N T f g (p+q) (by omega) (by omega)

theorem multiply_stage (M N T : Coh R) {p : ℕ}
    (f : ZeroRows k M N p) (g : ZeroRows k N T p) :
    multiply k M N T (jZero k N T p g) (jZero k M N p f) =
      jZero k M T p (g.comp f) := by
  rw [multiply_common k M N T f g p le_rfl le_rfl, rise_self, rise_self]

def unit (M : Coh R) : ZeroLimit k M M := jZero k M M 0 LinearMap.id

theorem unit_left (M N : Coh R) (x : ZeroLimit k M N) :
    multiply k M N N (unit k N) x = x := by
  obtain ⟨p,f,rfl⟩ := Module.DirectLimit.exists_of (G:=ZeroRows k M N) (f:=zeroRise k M N) x
  change multiply k M N N (jZero k N N 0 LinearMap.id) (jZero k M N p f) = jZero k M N p f
  rw [multiply_common k M N N f LinearMap.id p le_rfl (Nat.zero_le p), rise_ident, rise_self,
    LinearMap.id_comp]

theorem unit_right (M N : Coh R) (x : ZeroLimit k M N) :
    multiply k M M N x (unit k M) = x := by
  obtain ⟨p,g,rfl⟩ := Module.DirectLimit.exists_of (G:=ZeroRows k M N) (f:=zeroRise k M N) x
  change multiply k M M N (jZero k M N p g) (jZero k M M 0 LinearMap.id) = jZero k M N p g
  rw [multiply_common k M M N LinearMap.id g p (Nat.zero_le p) le_rfl, rise_ident, rise_self,
    LinearMap.comp_id]

#print axioms rise_ident
#print axioms rise_compose
#print axioms family_of
#print axioms family_inverse_of
#print axioms multiply_common
#print axioms multiply_sum
#print axioms unit_left
#print axioms unit_right

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ColimitProduct
end
