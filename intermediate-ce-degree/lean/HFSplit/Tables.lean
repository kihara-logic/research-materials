module

public import HFSplit.Numerals

@[expose] public section

/-!
# Fitting one sequence into one extra power set (Lemma 9)

Write m = a+2. For each z in the i-th entry put {i,z} in the row, adding
the marker {1} exactly when z ∈ i. Its code 2 differs from every ordinal
code. In the marked case the larger ordinal is i, otherwise the least
ordinal member is i, including the singleton case. This proves injectivity
without using a nested ordered pair. If a ≥ 3 and i < a, all tag members
lie in V_a, so `rowCode` lies in V_(a+2). See `V14Audit.read_all` for
reading arbitrary rows, including rows with irrelevant extra elements.
-/
/-! The rank-sensitive coding in Lemma 9 (Tables). Here h = 2s-2.
A row codes b elements of V_h by one element of V_(h+1).
A subset of the set of rows is one element of V_(h+2). -/
namespace HFSplit
open Classical
noncomputable section

def tag (i z : ℕ) : ℕ :=
  (2 ^ ord i ||| 2 ^ z) ||| if (ord i).testBit z then 2 ^ 2 else 0

theorem bit_tag (i z w : ℕ) :
    (tag i z).testBit w = true ↔
      ord i = w ∨ z = w ∨ ((ord i).testBit z = true ∧ 2 = w) := by
  unfold tag
  split <;> simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    <;> simp_all [or_assoc]

theorem ord_ne_marker (i) : ord i ≠ 2 := by
  rcases i with _|_|i
  · decide
  · decide
  · have := ord_strict.monotone (show 2 ≤ i+2 by omega)
    rw [show ord 2 = 3 by decide] at this
    exact ne_of_gt (lt_of_lt_of_le (by decide : 2 < 3) this)

theorem tag_inj {i j z w} (h : tag i z = tag j w) : i = j ∧ z = w := by
  have eq (x) := (bit_tag i z x).symm.trans
    ((congrArg (fun u : ℕ => u.testBit x = true) h).to_iff.trans (bit_tag j w x))
  have a := (eq (ord i)).mp (Or.inl rfl)
  have b := (eq (ord j)).mpr (Or.inl rfl)
  have c := (eq z).mp (Or.inr (Or.inl rfl))
  have d := (eq w).mpr (Or.inr (Or.inl rfl))
  have e := eq 2
  have hi := ord_ne_marker i
  have hj := ord_ne_marker j
  by_cases he : i = j
  · subst j
    have self : (ord i).testBit (ord i) ≠ true :=
      fun h' => (Nat.lt_irrefl _) (mem_smaller h')
    grind
  · have hn := ord_strict.injective.ne he
    have hw : w = ord i := by grind
    have hz : z = ord j := by grind
    subst w z
    rcases lt_or_gt_of_ne he with hlt | hgt
    · have ht := (bit_ord j (ord i)).mpr ⟨i,hlt,rfl⟩
      have hf : (ord i).testBit (ord j) ≠ true :=
        fun h' => (not_lt_of_ge (ord_strict hlt).le) (mem_smaller h')
      grind
    · have ht := (bit_ord i (ord j)).mpr ⟨j,hgt,rfl⟩
      have hf : (ord j).testBit (ord i) ≠ true :=
        fun h' => (not_lt_of_ge (ord_strict hgt).le) (mem_smaller h')
      grind

/-- Write h = a+1. Tags of members of coordinates of V_h must lie in V_h. -/
theorem tag_lt {a i z} (ha : 3 ≤ a) (hi : i < a) (hz : z < level a) :
    tag i z < level (a+1) := by
  have h2 : 2 < level a := lt_of_lt_of_le (show 2 < level 3 by decide)
    (level_strict.monotone ha)
  rw [level_succ]
  apply Nat.or_lt_two_pow
  · exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (ord_lt hi))
      (Nat.pow_lt_pow_right (by decide) hz)
  · split
    · exact Nat.pow_lt_pow_right (by decide) h2
    · exact Nat.two_pow_pos _

abbrev Row (b : ℕ) := Fin b → ℕ

def Fits {b} (a : ℕ) (f : Row b) := ∀ i, f i < level (a+1)

def rowCode {b} (a : ℕ) (f : Row b) :=
  pack (fun u => decide (∃ i : Fin b, ∃ z < level a,
    (f i).testBit z = true ∧ tag i z = u)) (level (a+1))

theorem row_lt {b} (a : ℕ) (f : Row b) : rowCode a f < level (a+2) :=
  pack_lt _ _

/-- Read a coordinate by checking all of its possible members. -/
def readAt (a R i x : ℕ) :=
  x < level (a+1) ∧ ∀ z < level a, x.testBit z = R.testBit (tag i z)

theorem read_bit {a b} (ha : 3 ≤ a) (hb : b ≤ a) (f : Row b) (i : Fin b)
    {z} (hz : z < level a) : (rowCode a f).testBit (tag i z) = (f i).testBit z := by
  unfold rowCode
  rw [bit_pack (tag_lt ha (i.isLt.trans_le hb) hz)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j,w,_,hw,he⟩
    obtain ⟨hij,rfl⟩ := tag_inj he
    exact Fin.ext hij ▸ hw
  · exact fun h => ⟨i,z,hz,h,rfl⟩

theorem read_correct {a b} (ha : 3 ≤ a) (hb : b ≤ a) {f : Row b} (hf : Fits a f)
    (i : Fin b) (x) : readAt a (rowCode a f) i x ↔ x = f i := by
  constructor
  · rintro ⟨hx,h⟩
    apply Nat.eq_of_testBit_eq
    intro z
    by_cases hz : z < level a
    · exact (h z hz).trans (read_bit ha hb f i hz)
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hz)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx le),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf i) le)]
  · rintro rfl
    exact ⟨hf i,fun _ hz => (read_bit ha hb f i hz).symm⟩

theorem row_inj {a b} (ha : 3 ≤ a) (hb : b ≤ a) {f g : Row b}
    (hf : Fits a f) (hg : Fits a g) (he : rowCode a f = rowCode a g) : f = g := by
  funext i
  apply (read_correct ha hb hg i _).mp
  rw [← he]
  exact (read_correct ha hb hf i _).mpr rfl

end
end HFSplit
