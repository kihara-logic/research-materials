module

public import HFSplit.Detection

@[expose] public section

/-!
# Naming an input with a depth budget

`ord n` represents the von Neumann ordinal n. In the pure membership
language, name zero by emptiness, then quantify a predecessor y and check
x = y ∪ {y} extensionally. `depth_num` charges exactly n+1, and `sat_num`
identifies the unique possible witness when the numeral fits. The same
construction names the fixed cutoff 64 and the variable external input e.
-/
namespace HFSplit

def ord : ℕ → ℕ
  | 0 => 0
  | n+1 => ord n ||| 2 ^ ord n

theorem bit_ord_succ (n z) :
    (ord (n+1)).testBit z = true ↔ (ord n).testBit z = true ∨ z = ord n := by
  simp only [ord,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  rw [eq_comm (a := z)]

theorem ord_strict : StrictMono ord := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hh := (bit_ord_succ n (ord n)).mpr (Or.inr rfl)
  by_contra! h
  rw [Nat.testBit_lt_two_pow (lt_of_le_of_lt h Nat.lt_two_pow_self)] at hh
  contradiction

theorem ord_small (n) : ord n < level (n+1) := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [ord,level_succ (n+1)]
    exact Nat.or_lt_two_pow (ih.trans Nat.lt_two_pow_self)
      (Nat.pow_lt_pow_right (by decide) ih)

theorem ord_lt {n j} (h : n < j) : ord n < level j :=
  (ord_small n).trans_le (level_strict.monotone h)

theorem bit_ord (n z) : (ord n).testBit z = true ↔ ∃ m < n, ord m = z := by
  induction n with
  | zero => simp [ord]
  | succ n ih =>
    rw [bit_ord_succ,ih,Nat.exists_lt_succ_right,eq_comm (a := z)]

theorem mem_smaller {x y : ℕ} (h : y.testBit x = true) : x < y := by
  by_contra! he
  rw [Nat.testBit_lt_two_pow (he.trans_lt Nat.lt_two_pow_self)] at h
  contradiction

theorem hf_ext {x y M : ℕ} (hx : x < M) (hy : y < M)
    (h : ∀ z < M, x.testBit z = true ↔ y.testBit z = true) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro z
  apply Bool.eq_iff_iff.mpr
  by_cases hz : z < M
  · exact h z hz
  · exact ⟨fun hh => (hz ((mem_smaller hh).trans hx)).elim,
      fun hh => (hz ((mem_smaller hh).trans hy)).elim⟩

namespace Form
variable {k : ℕ}

def disj (f g : Form k) := neg (conj (neg f) (neg g))
def equiv (f g : Form k) := conj (disj (neg f) g) (disj (neg g) f)
def every (f : Form (k+1)) : Form k := neg (ex (neg f))

theorem sat_disj (p q : Form k) (M a) :
    (disj p q).sat M a ↔ p.sat M a ∨ q.sat M a := by
  simp only [disj,sat]
  tauto

theorem sat_equiv (p q : Form k) (M a) :
    (equiv p q).sat M a ↔ (p.sat M a ↔ q.sat M a) := by
  simp only [equiv,sat,sat_disj]
  tauto

theorem sat_every (p : Form (k+1)) (M a) :
    (every p).sat M a ↔ ∀ z < M, p.sat M (z::a) := by
  simp [every,sat]

/-- Free variables y, x. The formula states x = y ∪ {y}. -/
def successor (k : ℕ) : Form (k+2) :=
  every (equiv (mem 0 ⟨2,by omega⟩)
    (disj (mem 0 ⟨1,by omega⟩) (eq 0 ⟨1,by omega⟩)))

def num : (n k : ℕ) → Form (k+1)
  | 0, k => every (neg (mem 0 ⟨1,by omega⟩))
  | n+1, k => ex (conj (num n (k+1)) (successor k))

theorem depth_num (n k) : (num n k).depth = n+1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change max (num n (k+1)).depth 1 + 1 = _
    rw [ih]; omega

theorem sat_num (n k M x) (a : Env) (hx : x < M) :
    (num n k).sat M (x::a) ↔ x = ord n := by
  induction n generalizing k x a with
  | zero =>
    simp only [num,sat_every,sat,Fin.val_zero,List.getD_cons_zero,List.getD_cons_succ,ord]
    constructor
    · intro h
      exact hf_ext hx (by omega : 0 < M) fun z hz => by simp [h z hz]
    · rintro rfl; simp
  | succ n ih =>
    simp only [num,sat,successor,sat_every,sat_equiv,sat_disj,Fin.val_zero,
      List.getD_cons_zero,List.getD_cons_succ]
    constructor
    · rintro ⟨y,hy,hnum,hs⟩
      obtain rfl : y = ord n := (ih _ _ _ hy).mp hnum
      apply Nat.eq_of_testBit_eq
      intro z
      apply Bool.eq_iff_iff.mpr
      rw [bit_ord_succ]
      by_cases hz : z < M
      · exact hs z hz
      · exact ⟨fun h => (hz ((mem_smaller h).trans hx)).elim,fun h => by
          rcases h with h|rfl
          · exact (hz ((mem_smaller h).trans hy)).elim
          · exact (hz hy).elim⟩
    · rintro rfl
      have hy := (ord_strict (Nat.lt_succ_self n)).trans hx
      exact ⟨ord n,hy,(ih _ _ _ hy).mpr rfl,fun z _ => bit_ord_succ n z⟩

end Form
end HFSplit
