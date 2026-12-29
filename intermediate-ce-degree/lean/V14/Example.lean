module
public import V14.Base
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Example 3. Why (1,2,2) is a yes instance

Compare V₄ and V₆. On move one match nonemptiness and whether some point
contains the chosen point. The three possible profiles have representatives
∅, {∅}, and the entire preceding level. On move two equality, membership
in either direction and incomparability exhaust the possibilities. If m
counts the preceding level, at most m points lie below x, at most 2^m/2
lie above it, and 2(m+1) < 2^m for m ≥ 4. This leaves an incomparable point.

A five-point chain separates the levels at depth three. Quantify the middle
once and test the two halves separately. The ordinals 0,…,4 work in V₆.
Four downward membership steps in V₄ would lead to an element of V₀.
-/
namespace V14Audit.Example
open HFSplit
set_option maxHeartbeats 250000
abbrev B (y x : ℕ) := y.testBit x = true
theorem irr (x) : ¬ B x x := fun h => (Nat.lt_irrefl _ (mem_smaller h))
theorem asym {x y} (h : B x y) : ¬B y x := fun h' => (Nat.lt_asymm (mem_smaller h) (mem_smaller h'))

/-- Flipping the bit for x bijects the sets containing x with those omitting it. -/
theorem half {m x : ℕ} (hx : x < m) :
    2 * ((Finset.range (2^m)).filter (fun z => B z x)).card = 2^m := by
  let R := Finset.range (2^m)
  let f := fun z : ℕ => z ^^^ 2^x
  have lt (z) (h : z ∈ R) : f z ∈ R :=
    Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp h)
      (Nat.pow_lt_pow_right (by decide) hx))
  have inv (z) : f (f z) = z := by simp [f,Nat.xor_assoc]
  have flip (z) : B (f z) x ↔ ¬B z x := by
    unfold B f;rw [Nat.testBit_xor,Nat.testBit_two_pow_self]
    cases z.testBit x <;> decide
  have eq : (R.filter (fun z => B z x)).card = (R.filter (fun z => ¬ B z x)).card := by
    apply Finset.card_bij (fun z _ => f z)
    · intro z h
      obtain ⟨hz,hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨lt z hz,fun hh => (flip z).mp hh hb⟩
    · intro z _ w _ h
      exact (inv z).symm.trans ((congrArg f h).trans (inv w))
    · intro z h
      obtain ⟨hz,hb⟩ := Finset.mem_filter.mp h
      exact ⟨f z,Finset.mem_filter.mpr ⟨lt _ hz,(flip z).mpr hb⟩,inv z⟩
  have hh := Finset.card_filter_add_card_filter_not (s := R) (fun z => B z x)
  rw [← eq,Finset.card_range] at hh
  exact (two_mul _).trans hh

theorem incomparable {m} (hm : 4 ≤ m) (x) (hx : x < 2^m) :
    ∃ z < 2^m, z ≠ x ∧ ¬B x z ∧ ¬ B z x := by
  have bound : 2*(m+1) < 2^m := by
    clear hx
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ];omega
  let R := Finset.range (2^m)
  let C := R.filter (fun z => B z x)
  have hc : 2*C.card ≤ 2^m := by
    by_cases ht : x < m
    · exact (half ht).le
    · have he : C = ∅ := by
        ext z; simp only [C,Finset.mem_filter,Finset.notMem_empty,iff_false]
        rintro ⟨hz,h⟩
        exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
          ((Finset.mem_range.mp hz).trans_le (Nat.pow_le_pow_right (by decide) (by omega : m ≤ x)))).symm.trans h)
      rw [he];simp
  by_contra! h
  have sub : R ⊆ (Finset.range m ∪ C) ∪ {x} := by
    intro z hz
    have hz' := Finset.mem_range.mp hz
    by_cases he : z = x
    · exact Finset.mem_union_right _ (by simp [he])
    apply Finset.mem_union_left
    by_cases hl : z < m
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hl)
    have no : ¬B x z := fun hb => Bool.false_ne_true ((Nat.testBit_lt_two_pow
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m ≤ z)))).symm.trans hb)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h z hz' he no⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have le' := Finset.card_union_le (Finset.range m) C
  rw [Finset.card_range,Finset.card_singleton] at le
  rw [Finset.card_range] at le'
  omega

theorem pair_eq {m n x y a b : ℕ}
    (he : a = x ↔ b = y) (h1 : B x a ↔ B y b) (h2 : B a x ↔ B b y) :
    code m 0 [a,x] = code n 0 [b,y] := by
  apply (code_zero (k := 2) rfl rfl).mpr
  intro i j;fin_cases i <;> fin_cases j
  · exact ⟨iff_of_true rfl rfl,Bool.eq_iff_iff.mpr (iff_of_false (irr a) (irr b))⟩
  · exact ⟨he,Bool.eq_iff_iff.mpr h1⟩
  · exact ⟨eq_comm.trans (he.trans eq_comm),Bool.eq_iff_iff.mpr h2⟩
  · exact ⟨iff_of_true rfl rfl,Bool.eq_iff_iff.mpr (iff_of_false (irr x) (irr y))⟩

theorem reply {m n x y} (hn : 4 ≤ n) (hy : y < 2^n)
    (h1 : x ≠ 0 ↔ y ≠ 0) (h2 : x < m ↔ y < n) (a) (ha : a < 2^m) :
    ∃ b < 2^n, code (2^m) 0 [a,x] = code (2^n) 0 [b,y] := by
  by_cases he : a = x
  · subst a; exact ⟨y,hy,pair_eq (by simp) (iff_of_false (irr _) (irr _)) (iff_of_false (irr _) (irr _))⟩
  by_cases h : B x a
  · have hp := h1.mp (by have := mem_smaller h;omega)
    obtain ⟨b,hb⟩ : ∃ b, B y b := by
      by_contra! hh; apply hp; apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
      exact iff_of_false (hh i) (by simp)
    exact ⟨_,(mem_smaller hb).trans hy,pair_eq (iff_of_false he (mem_smaller hb).ne)
      (iff_of_true h hb) (iff_of_false (asym h) (asym hb))⟩
  by_cases h' : B a x
  · have hx : x < m := by
      by_contra! hge;exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
        (ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge))).symm.trans h')
    have hb : B (2^y) y := Nat.testBit_two_pow_self
    exact ⟨_,Nat.pow_lt_pow_right (by decide) (h2.mp hx),pair_eq (iff_of_false he (mem_smaller hb).ne')
      (iff_of_false h (asym hb)) (iff_of_true h' hb)⟩
  obtain ⟨z,hz,hne,hz1,hz2⟩ := incomparable hn y hy
  exact ⟨z,hz,pair_eq (iff_of_false he hne) (iff_of_false h hz1) (iff_of_false h' hz2)⟩

theorem first {m n} (hm : 4 ≤ m) (hn : 4 ≤ n) (x) (hx : x < 2^m) :
    ∃ y < 2^n, code (2^m) 1 [x] = code (2^n) 1 [y] := by
  obtain ⟨y,hy,h1,h2⟩ : ∃ y < 2^n, (x ≠ 0 ↔ y ≠ 0) ∧ (x < m ↔ y < n) := by
    have := Nat.lt_two_pow_self (n := n)
    by_cases h : x = 0
    · exact ⟨0,by omega,by omega,by omega⟩
    by_cases h' : x < m
    · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨2^n-1,by omega,by omega,by omega⟩
  refine ⟨y,hy,(code_step (a := [x]) (b := [y]) (N := 2^m) (M := 2^n) (r := 0) rfl).mpr ⟨reply hn hy h1 h2,?_⟩⟩
  intro b hb;obtain ⟨a,ha,h⟩ := reply hm hx h1.symm h2.symm b hb
  exact ⟨a,ha,h.symm⟩

theorem equal2 : Same 2 2 3 := by
  have aux (m n : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n) : code (2^m) 2 [] = code (2^n) 2 [] := by
    apply (code_step (a := []) (b := []) (N := 2^m) (M := 2^n) (r := 1) rfl).mpr; refine ⟨first hm hn,?_⟩
    intro y hy;obtain ⟨x,hx,h⟩ := first hn hm y hy;exact ⟨x,hx,h.symm⟩
  apply (typ_iff (by decide : 0 < 2)).mp
  unfold typ
  have hl (i) : size (i+1) = 2^level (2*i+1) := by
    rw [size,show 2*(i+1)=2*i+1+1 by omega,level_succ]
  rw [hl 1,hl 2]
  exact aux _ _ (by decide) (level_strict.monotone (by decide : 3 ≤ 5))

def chain5 : Form 0 := .ex (.conj
  (.ex (.ex (.conj (.mem 0 1) (.mem 1 2))))
  (.ex (.ex (.conj (.mem 2 1) (.mem 1 0)))))
theorem depth5 : chain5.depth = 3 := rfl
theorem at6 : chain5.holds 3 := by
  have h (i) : B (ord (i+1)) (ord i) := (bit_ord_succ _ _).mpr (.inr rfl)
  have b (i) (hi : i < 6) : ord i < size 3 := ord_lt hi
  exact ⟨_,b 2 (by decide),⟨_,b 1 (by decide),_,b 0 (by decide),h 0,h 1⟩,
    ⟨_,b 3 (by decide),_,b 4 (by decide),h 2,h 3⟩⟩
theorem at4 : ¬chain5.holds 2 := by
  rintro ⟨x,_,⟨y,_,z,_,h1,h2⟩,u,_,v,hv,h3,h4⟩
  exact Nat.not_lt_zero z (down (a := 0) (down (a := 1) (down (a := 2)
    (down (a := 3) hv h4) h3) h2) h1)
theorem different3 : ¬Same 3 2 3 := fun h => at4 ((h _ depth5.le).mpr at6)

theorem example3 : Split (query 1 2 2) := by
  apply (split_query (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 2)).mpr
  refine ⟨fun i => if i.val = 0 then 2 else 3,?_,?_⟩
  · intro i;fin_cases i
    · exact ⟨by decide,fun _ _ => Iff.rfl⟩
    · exact ⟨by decide,fun p hp => (equal2 p hp).symm⟩
  · intro i j;fin_cases i <;> fin_cases j
    · exact fun h => (h rfl).elim
    · exact fun _ => different3
    · exact fun _ h => different3 fun p hp => (h p hp).symm
    · exact fun h => (h rfl).elim
end V14Audit.Example
