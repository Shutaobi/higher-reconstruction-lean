import HigherReconstruction.PeifferOrdinaryCohomology

/-! # Comparison of the all-arity resolution with curried arities two and three -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

def unpack2 (f : List A → M) (x y : A) := f [x,y]
def unpack3 (f : List A → M) (x y z : A) := f [x,y,z]

def pack2 (f : A → A → M) : List A → M
  | [x,y] => f x y
  | _ => 0

def pack3 (g : A → A → A → M) : List A → M
  | [x,y,z] => g x y z
  | _ => 0

omit [Ring A] in
theorem pure2 (f : A → A → M) : Pure 2 (pack2 f) := by
  rintro (_|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩) h <;> first | rfl | exact False.elim (h rfl)

omit [Ring A] in
theorem pure3 (g : A → A → A → M) : Pure 3 (pack3 g) := by
  rintro (_|⟨x,_|⟨y,_|⟨z,_|⟨w,l⟩⟩⟩⟩) h <;> first | rfl | exact False.elim (h rfl)

omit [Ring A] in
theorem ext3 {f g : List A → M} (hf : Pure 3 f) (hg : Pure 3 g)
    (eq : ∀ x y z, f [x,y,z] = g [x,y,z]) : f = g := by
  funext l
  by_cases h : (l.length : ℤ) = 3
  · rcases l with (_|⟨x,_|⟨y,_|⟨z,_|⟨w,l⟩⟩⟩⟩)
      <;> simp only [List.length_nil,List.length_cons,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at h
      <;> first | omega | exact eq _ _ _
  · rw [hf l h,hg l h]

omit [Ring A] in
theorem closed4 {f : List A → M} (hf : Pure 4 f) (eq : ∀ x y z w, f [x,y,z,w] = 0) :
    f = 0 := by
  funext l
  by_cases h : (l.length : ℤ) = 4
  · rcases l with (_|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨v,l⟩⟩⟩⟩⟩)
      <;> simp only [List.length_nil,List.length_cons,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at h
      <;> first | omega | exact eq _ _ _ _
  · exact hf l h

theorem normal2 {f : List A → M} (hf : Normal k f) : Normal2 k (unpack2 f) :=
  ⟨fun x x' y => hf.add [] [y] x x', fun x y y' => hf.add [x] [] y y',
    fun r x y => hf.smul [] [y] r x, fun r x y => hf.smul [x] [] r y,
    fun y => hf.one [] [y],fun x => hf.one [x] []⟩

theorem normal_pack2 {f : A → A → M} (hf : Normal2 k f) : Normal k (pack2 f) := by
  constructor <;> rintro (_|⟨u,_|⟨v,_|⟨j,p⟩⟩⟩) (_|⟨x,_|⟨y,q⟩⟩) <;> intros <;>
    simp only [List.nil_append,List.cons_append,pack2,hf.add1,hf.add2,hf.smul1,hf.smul2,
      hf.one1,hf.one2,smul_zero,add_zero]

variable (a : Actions k C A M)

theorem normal_pack3 {g : A → A → A → M} (hg : a.Cycle g) : Normal k (pack3 g) := by
  constructor <;> rintro (_|⟨u,_|⟨v,_|⟨w,_|⟨j,p⟩⟩⟩⟩) (_|⟨x,_|⟨y,_|⟨z,q⟩⟩⟩) <;> intros <;>
    simp only [List.nil_append,List.cons_append,pack3,hg.add1,hg.add2,hg.add3,
      hg.smul1,hg.smul2,hg.smul3,hg.one1,hg.one2,hg.one3,smul_zero,add_zero]

theorem d_two (f : List A → M) (x y z : A) :
    d a f [x,y,z] = d2 a.left a.right (unpack2 f) x y z := by
  change delta a f [x,y,z] = _
  simp only [delta,rest,unpack2,d2,Actions.left,Actions.right]
  abel

theorem d_three (f : List A → M) (x y z w : A) :
    d a f [x,y,z,w] = d3 a.left a.right (unpack3 f) x y z w := by
  change delta a f [x,y,z,w] = _
  simp only [delta,rest,unpack3,d3,Actions.left,Actions.right]
  abel

#print axioms normal_pack2
#print axioms normal_pack3
#print axioms d_two
#print axioms d_three
end Ordinary
end HigherReconstruction.FixedPhi

