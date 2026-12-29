module

public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# A finite code for each bounded theory (Lemma 4)

Start with the empty set and iterate power set. Membership y ∈ x means bit y of x
is set. Inductively the elements of V_h have codes 0 through level h − 1,
with `powersetEquiv` giving the induction step. In particular `size i` counts V_(2i).

At a tuple of length k with r rounds left, store all atomic answers if r = 0.
Otherwise store the SET of codes of one-point extensions. Repetitions cannot
affect a response. A leaf uses 2k² bits, and each step back costs one power
set. Thus `bound k r` is the (r+1)-fold tower starting at 2(k+r)².
At the empty tuple `typ r i` lies below `cap r`. Equality of these numbers
is the back-and-forth condition `code_step`. See `typ_iff` for its meaning.
-/
/-! Ackermann coding, finite membership structures and types of tuples. -/
namespace HFSplit

def pack (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i v => 2 ^ i * (p i).toNat + v) n

theorem pack_lt (p : ℕ → Bool) (n : ℕ) : pack p n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change 2 ^ n * (p n).toNat + pack p n < _
    rw [pow_succ]
    cases p n <;> simp <;> omega

theorem bit_pack {i n : ℕ} (hi : i < n) (p : ℕ → Bool) :
    (pack p n).testBit i = p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (2 ^ n * (p n).toNat + pack p n).testBit i = _
    rw [Nat.testBit_two_pow_mul_add _ (pack_lt p n)]
    split
    · exact ih ‹_›
    · obtain rfl : i = n := by omega
      cases p i <;> simp

theorem pack_eq {n : ℕ} {p q : ℕ → Bool} :
    pack p n = pack q n ↔ ∀ i < n, p i = q i := by
  constructor
  · intro h i hi
    rw [← bit_pack hi p, h, bit_pack hi]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · rw [bit_pack hi, bit_pack hi, h i hi]
    · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow ((pack_lt p n).trans_le h'),
        Nat.testBit_lt_two_pow ((pack_lt q n).trans_le h')]

def tower (a r : ℕ) : ℕ := Nat.rec a (fun _ v => 2 ^ v) r
def level (j : ℕ) := tower 0 j
def size (n : ℕ) := level (2*n)

theorem level_zero : level 0 = 0 := rfl
theorem level_succ (j) : level (j+1) = 2 ^ level j := rfl
theorem level_strict : StrictMono level :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_two_pow_self

/-- The elements of V_(j+1) are exactly all subsets of V_j, without duplicates. -/
def powersetEquiv (j : ℕ) : Fin (level (j+1)) ≃ (Fin (level j) → Bool) where
  toFun x i := x.val.testBit i.val
  invFun f := ⟨pack (fun i => if h : i < level j then f ⟨i,h⟩ else false) (level j),
    pack_lt _ _⟩
  left_inv x := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < level j
    · simp [bit_pack hi, hi]
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
      have hx : x.val < 2 ^ level j := x.isLt
      rw [Nat.testBit_lt_two_pow ((pack_lt _ _).trans_le le),
        Nat.testBit_lt_two_pow (hx.trans_le le)]
  right_inv f := by
    funext i
    simp [bit_pack i.isLt, i.isLt]

def bound (k r : ℕ) := tower (2 * (k+r)^2) (r+1)
theorem bound_zero (k) : bound k 0 = 2 ^ (2 * k^2) := rfl
theorem bound_step (k r) : bound k (r+1) = 2 ^ bound (k+1) r := by
  unfold bound
  rw [show k+1+r = k+(r+1) by omega]
  rfl

abbrev Env := List ℕ

/-- At index 2⟨i,j⟩ test equality, at 2⟨i,j⟩+1 test membership. -/
def atom (a : Env) (z : ℕ) : Bool :=
  let i := a.getD (z/2).unpair.1 0
  let j := a.getD (z/2).unpair.2 0
  if z%2 = 0 then decide (i=j) else j.testBit i

def code (N : ℕ) : ℕ → Env → ℕ
  | 0, a => pack (atom a) (2*a.length^2)
  | r+1, a =>
    let children := (List.range N).map fun x => code N r (x::a)
    pack (fun i => children.contains i) (bound (a.length+1) r)

theorem code_lt (N r a) : code N r a < bound a.length r := by
  cases r with
  | zero => exact pack_lt _ _
  | succ r => rw [bound_step]; exact pack_lt _ _

def typ (r n : ℕ) := code (size n) r []
def cap (r : ℕ) := bound 0 r
theorem typ_lt (r n) : typ r n < cap r := code_lt _ _ _

theorem code_step {N M r : ℕ} {a b : Env} (len : a.length = b.length) :
    code N (r+1) a = code M (r+1) b ↔
      (∀ x < N, ∃ y < M, code N r (x::a) = code M r (y::b)) ∧
      (∀ y < M, ∃ x < N, code N r (x::a) = code M r (y::b)) := by
  have hmem (l k : List ℕ) (z : ℕ) : l.contains z = k.contains z ↔ (z ∈ l ↔ z ∈ k) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  simp only [code, len, pack_eq, hmem, List.mem_map,
    List.mem_range]
  constructor
  · intro h
    constructor
    · intro x hx
      have hb := code_lt N r (x::a)
      simp only [List.length_cons, len] at hb
      obtain ⟨y,hy,he⟩ := (h _ hb).mp ⟨x,hx,rfl⟩
      exact ⟨y,hy,he.symm⟩
    · intro y hy
      exact (h _ (code_lt M r (y::b))).mpr ⟨y,hy,rfl⟩
  · rintro ⟨f,g⟩ i _
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := f x hx
      exact ⟨y,hy,he.symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact g y hy

end HFSplit
