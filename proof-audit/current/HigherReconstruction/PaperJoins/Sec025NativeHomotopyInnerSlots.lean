import HigherReconstruction.PaperJoins.Sec025NativeHomotopyNil

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
open PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

private theorem nativeHomotopyWalk_append21 (l r : List A) :
    N.nativeHomotopyWalk21 (l++r) =
      (N.nativeHomotopyWalk21 l).append (N.nativeHomotopyWalk21 r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let x : U.c.X (g a+1) := Classical.choose (N.get (atom_grade g a))
    exact congrArg (fun tail : Walk (Table.single U) () () =>
      (Walk.cons x tail : Walk (Table.single U) () ())) ih

private def nativeHomotopyEncoded21 (h : TermsAt (Table.single U) (-1))
    (v : Walk (Table.single U) () ()) : Letters k A :=
  N.encode (v.deg+(-1)) (h v rfl)

private theorem nativeHomotopyEncoded_slot21 {p n : ℤ}
    (h : TermsAt (Table.single U) (-1))
    (v u : Walk (Table.single U) () ())
    (hn : v.deg + (p-1+u.deg) + (-1) = n) (a : U.c.X p) :
    N.encode n (Slot h v u hn a) =
      N.nativeHomotopyEncoded21 h (v.append (.cons a u)) := by
  have he : (v.append (.cons a u)).deg + (-1) = n := by
    rw [deg_append,deg_cons]; exact hn
  cases he
  rfl

private theorem nativeSlotAtom21 (h : TermsAt (Table.single U) (-1))
    (l r : List A) (a : A) :
    let v := N.nativeHomotopyWalk21 l
    let u := N.nativeHomotopyWalk21 r
    let x := Classical.choose (N.get (atom_grade g a))
    corestrict (N.nativeHomotopyOp21 h (word l * letter (N.encode (g a+1) x) * word r)) =
      -N.encode _ (Slot h v u rfl x) := by
  dsimp only
  have wval : word l * letter (N.encode (g a+1) (Classical.choose (N.get (atom_grade g a)))) *
      word r = (word (l++a::r) : Words k A) := by
    rw [Classical.choose_spec (N.get (atom_grade g a)),letter₀,letter_single,one_smul,
        ← word_append,← word_append]
    simp [List.append_assoc]
  rw [wval]
  have qr := congrFun (N.read_nativeHomotopyOp21 h) (l++a::r)
  change corestrict (N.nativeHomotopyOp21 h (word (l++a::r))) =
      -N.nativeHomotopyLetter21 h (l++a::r) at qr
  rw [qr]
  apply congrArg (fun x : Letters k A => -x)
  rw [N.nativeHomotopyEncoded_slot21]
  change N.nativeHomotopyEncoded21 h (N.nativeHomotopyWalk21 (l++(a::r))) = _
  rw [N.nativeHomotopyWalk_append21]
  rfl

private theorem coordinateLinearExtAtoms21 {M : Type*} [AddCommMonoid M] [Module k M]
    (p : ℤ) (F G : U.c.X p →ₗ[k] M)
    (atoms : ∀ (x : U.c.X p) (a : A), N.encode p x = Finsupp.single a 1 → F x = G x) :
    F = G := by
  classical
  ext x
  let b := N.encode p x
  have ga (a : A) (ha : a ∈ b.support) :
      Grade g (p-1) (Finsupp.single a (1:k)) := by
    have eqn : g a = p-1 := N.grade x a ha
    rw [← eqn]; exact atom_grade g a
  let lift : A → U.c.X p := fun a => if ha : a ∈ b.support then
    Classical.choose (N.onto (p:=p) (ga a ha)) else 0
  have lift_eq (a : A) (ha : a ∈ b.support) :
      N.encode p (lift a) = Finsupp.single a 1 := by
    dsimp only [lift]
    rw [dif_pos ha]
    exact Classical.choose_spec (N.onto (p:=p) (ga a ha))
  have rep : (∑ a ∈ b.support, b a • lift a) = x := by
    apply N.injective p
    rw [map_sum]
    calc
      _ = ∑ a ∈ b.support, Finsupp.single a (b a) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [map_smul,lift_eq a ha,Finsupp.smul_single',mul_one]
      _ = b := Finsupp.sum_single b
  calc
    F x = F (∑ a ∈ b.support, b a • lift a) := congrArg F rep.symm
    _ = G (∑ a ∈ b.support, b a • lift a) := by
      simp only [map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [atoms (lift a) a (lift_eq a ha)]
    _ = G x := congrArg G rep

/-- One and only one variable entry is required when the native differential
acts by d or combines two neighbouring raw basis letters. The remaining
prefix and suffix are the original chosen lifts, in original order. -/
theorem nativeHomotopySlot21 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h)
    (l r : List A) (p : ℤ) (x : U.c.X p) :
    let v := N.nativeHomotopyWalk21 l
    let u := N.nativeHomotopyWalk21 r
    corestrict (N.nativeHomotopyOp21 h (word l * letter (N.encode p x) * word r)) =
      -N.encode _ (Slot h v u rfl x) := by
  let v := N.nativeHomotopyWalk21 l
  let u := N.nativeHomotopyWalk21 r
  let n := v.deg + (p-1+u.deg) + (-1)
  obtain ⟨S,hS⟩ := hm (p:=p) (n:=n) v u rfl
  let F : U.c.X p →ₗ[k] Letters k A := {
    toFun := fun a => corestrict (N.nativeHomotopyOp21 h (word l * letter (N.encode p a) * word r))
    map_add' := by intro a b; simp only [map_add,mul_add,add_mul]
    map_smul' := by intro a b; simp only [map_smul,mul_smul_comm,smul_mul_assoc,RingHom.id_apply] }
  let G : U.c.X p →ₗ[k] Letters k A := -((N.encode n).comp S)
  have equal : F = G := by
    apply N.coordinateLinearExtAtoms21 p F G
    intro a i ha
    change corestrict (N.nativeHomotopyOp21 h (word l * letter (N.encode p a) * word r)) =
      -(N.encode n (S a))
    rw [← hS a]
    have gi : g i = p-1 := by
      have hh := N.grade a
      rw [ha] at hh
      apply hh i
      simp
    have ep : p = g i+1 := by omega
    subst p
    have ea : a = Classical.choose (N.get (atom_grade g i)) :=
      N.injective _ (ha.trans (Classical.choose_spec (N.get (atom_grade g i))).symm)
    subst a
    exact N.nativeSlotAtom21 h l r i
  have done := LinearMap.congr_fun equal x
  change corestrict (N.nativeHomotopyOp21 h (word l * letter (N.encode p x) * word r)) =
      -(N.encode n (S x)) at done
  change corestrict (N.nativeHomotopyOp21 h (word l * letter (N.encode p x) * word r)) =
      -(N.encode n (Slot (p:=p) (n:=n) h v u rfl x))
  exact done.trans (congrArg (fun y : U.c.X n => -(N.encode n y)) (hS x).symm)

/-- The actual negative *unary* coefficient of RawDG.m. Prefix Koszul
factor from insertionBar is deliberately outside this slot. -/
theorem nativeHomotopyUnarySlot21 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h)
    (l r : List A) (p : ℤ) (a : U.c.X p) :
    let v := N.nativeHomotopyWalk21 l
    let u := N.nativeHomotopyWalk21 r
    corestrict (N.nativeHomotopyOp21 h
      (word l * letter (-D.d (N.encode p a)) * word r)) =
      N.encode _ (Slot h v u rfl (U.c.d p a)) := by
  dsimp only
  rw [← N.d a,map_neg,mul_neg,neg_mul,map_neg,map_neg,N.nativeHomotopySlot21 h hm]
  simp

/-- The actual signed *binary* coefficient of RawDG.m on homogeneous
inputs in the original order. -/
theorem nativeHomotopyBinarySlot21 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h)
    (l r : List A) (p q : ℤ) (a : U.c.X p) (b : U.c.X q) :
    let v := N.nativeHomotopyWalk21 l
    let u := N.nativeHomotopyWalk21 r
    corestrict (N.nativeHomotopyOp21 h
      (word l * letter (koszulSign k (p-1) • D.mul (N.encode p a) (N.encode q b)) * word r)) =
      -(koszulSign k (p-1) • N.encode _ (Slot h v u rfl (U.m rfl a b))) := by
  dsimp only
  rw [← N.mul rfl a b,map_smul,mul_smul_comm,smul_mul_assoc,map_smul,map_smul,
      N.nativeHomotopySlot21 h hm,smul_neg]

#print axioms nativeHomotopySlot21
#print axioms nativeHomotopyUnarySlot21
#print axioms nativeHomotopyBinarySlot21
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
