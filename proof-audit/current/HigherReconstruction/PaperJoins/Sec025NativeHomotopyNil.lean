import HigherReconstruction.DiagonalPaintCoordinates

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
open PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

def nativeHomotopyInputs21 : (w : List A) → Inputs U.c (w.map (fun a => g a + 1))
  | [] => PUnit.unit
  | a::w => (Classical.choose (N.get (atom_grade g a)), nativeHomotopyInputs21 w)

theorem letters_nativeHomotopyInputs21 (w : List A) :
    N.letters _ (N.nativeHomotopyInputs21 w) = word w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change letter (N.encode _ (Classical.choose (N.get (atom_grade g i)))) *
      N.letters _ (N.nativeHomotopyInputs21 w) = _
    rw [Classical.choose_spec (N.get (atom_grade g i)),ih,letter₀,letter_single,
      one_smul,← word_append]
    rfl

def nativeHomotopyWalk21 (w : List A) : Walk (Table.single U) () () :=
  mono (Table.single U) () _ (N.nativeHomotopyInputs21 w)

def nativeHomotopyLetter21 (h : TermsAt (Table.single U) (-1)) (w : List A) :
    Letters k A :=
  let v := N.nativeHomotopyWalk21 w
  N.encode (v.deg + (-1)) (h v rfl)

theorem nativeHomotopyLetter_grade21 (h : TermsAt (Table.single U) (-1))
    (w : List A) :
    Grade g (((N.nativeHomotopyWalk21 w).deg + (-1)) - 1)
      (N.nativeHomotopyLetter21 h w) :=
  N.grade _

theorem nativeHomotopyWalk_degree21 (w : List A) :
    (N.nativeHomotopyWalk21 w).deg = degree g w := by
  unfold nativeHomotopyWalk21
  rw [mono_degree]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp_all [Terms.wt,degree]

theorem nativeHomotopyArrayGraded21 (h : TermsAt (Table.single U) (-1)) :
    ArrayGraded g (-2) (N.nativeHomotopyLetter21 h) := by
  intro w a ha
  have hv := N.nativeHomotopyLetter_grade21 h w
  rw [N.nativeHomotopyWalk_degree21 w] at hv
  have ht : ((degree g w + (-1)) - 1) = degree g w + (-2) := by omega
  rw [ht] at hv
  exact hv a ha

def nativeHomotopyOp21 (h : TermsAt (Table.single U) (-1)) : Op k A :=
  pack g (-2) (fun w => -N.nativeHomotopyLetter21 h w)

theorem nativeHomotopyOp_form21 (h : TermsAt (Table.single U) (-1)) :
    Form g (-2) (N.nativeHomotopyOp21 h) :=
by
  apply pack_form
  intro w a ha
  exact N.nativeHomotopyArrayGraded21 h w a (by simpa using ha)

theorem read_nativeHomotopyOp21 (h : TermsAt (Table.single U) (-1)) :
    read (N.nativeHomotopyOp21 h) = (fun w => -N.nativeHomotopyLetter21 h w) :=
  pack_read g (-2) _

private theorem nativeRawUnaryCore21 (D : RawDG k g) (x : Letters k A) :
    corestrict (D.b (letter x)) = -D.d x := by
  have eqn : ((corestrict (k:=k) (A:=A)).comp D.b).comp letter = -D.d := by
    apply Finsupp.lhom_ext
    intro i r
    have er : (Finsupp.single i r : Letters k A) = r • Finsupp.single i (1:k) := by
      rw [Finsupp.smul_single',mul_one]
    simp only [er,map_smul]
    apply congrArg (fun t : Letters k A => r • t)
    change corestrict (D.b (letter (Finsupp.single i 1))) = -D.d (Finsupp.single i 1)
    rw [letter_single,one_smul]
    exact congrFun D.b_read [i]
  exact LinearMap.congr_fun eqn x

theorem nativeHomotopy_diff_nil21 (h : TermsAt (Table.single U) (-1)) :
    read (D.bar.diff (-2) (N.nativeHomotopyOp21 h)) [] =
      D.d (N.nativeHomotopyLetter21 h []) := by
  let H := N.nativeHomotopyOp21 h
  have hi : corestrict (H 1) = -N.nativeHomotopyLetter21 h [] := by
    have eqn := congrFun (N.read_nativeHomotopyOp21 h) []
    change corestrict (H (word [])) = _ at eqn
    simpa only [word_nil] using eqn
  have hH : H 1 = letter (-N.nativeHomotopyLetter21 h []) := by
    calc
      H 1 = letter (corestrict (H 1)) := (N.nativeHomotopyOp_form21 h).empty.symm
      _ = _ := congrArg letter hi
  change corestrict (D.bar.diff (-2) H (word [])) = _
  rw [word_nil,D.bar.diff_eq]
  change corestrict ((D.b.comp H - koszulSign k (-2) • H.comp D.b) 1) = _
  rw [LinearMap.sub_apply,LinearMap.comp_apply,hH,LinearMap.smul_apply,
      LinearMap.comp_apply,D.b_zero,map_zero,smul_zero,sub_zero]
  rw [nativeRawUnaryCore21]
  simp

theorem nativeHomotopy_diff_nil_walk21 (h : TermsAt (Table.single U) (-1)) :
    read (D.bar.diff (-2) (N.nativeHomotopyOp21 h)) [] =
      N.encode 0 (U.c.d (-1) (h (.nil ()) rfl)) := by
  rw [N.nativeHomotopy_diff_nil21]
  change D.d (N.encode (-1) (h (.nil ()) rfl)) = _
  exact (N.d (h (.nil ()) rfl)).symm

private theorem symbol_read_nil21 (c : Cycle (Table.single U) 0) :
    read (symbolAt N c).val [] = N.encode 0 (c.terms (.nil ()) rfl) := by
  change symbol (symbolAt N c) (N.letters [] PUnit.unit) = _
  rw [← N.Taylor_encode,symbolAt_eq]; rfl

theorem actual_walkHomotopy_nil21 (c e : Cycle (Table.single U) 0)
    (p : Cohomologous c e) :
    ∃ h : TermsAt (Table.single U) (-1), Multilinear h ∧
      (∀ {x y} {n : ℤ} (v : Walk (Table.single U) x y) (d : v.deg + (-1) = n),
        c.terms v (n:=n+1) (by omega) - e.terms v (n:=n+1) (by omega) =
        ((Table.single U).hom x y).d n (h v d) - rhs h v (congrArg (·+1) d)) ∧
      read (D.bar.diff (-2) (N.nativeHomotopyOp21 h)) [] =
        read ((symbolAt N c).val - (symbolAt N e).val) [] := by
  obtain ⟨h,hm,hh⟩ := p
  refine ⟨h,hm,hh,?_⟩
  have he := hh (n:=-1) (.nil ()) rfl
  rw [rhs_empty,sub_zero] at he
  rw [N.nativeHomotopy_diff_nil_walk21]
  change _ = corestrict (((symbolAt N c).val - (symbolAt N e).val) (word []))
  rw [LinearMap.sub_apply,map_sub]
  change _ = read (symbolAt N c).val [] - read (symbolAt N e).val []
  rw [N.symbol_read_nil21,N.symbol_read_nil21,← map_sub]
  exact congrArg (N.encode 0) he.symm

#print axioms nativeHomotopyOp_form21
#print axioms read_nativeHomotopyOp21
#print axioms nativeHomotopy_diff_nil21
#print axioms actual_walkHomotopy_nil21
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
