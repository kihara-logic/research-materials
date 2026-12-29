module

public import HFSplit.Columns

@[expose] public section

/-!
# Bounds needed to read rows

`I C i` packages a definable ordinal with i < 2s−2. The context `early`
imposes the stronger bound i < s. Thus products in a formula can be built
by iterating successor once their fit has been proved. `subset_bits`
translates the internal subset test to the power set calculation.
-/
namespace HFSplit.FO
open Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {W : Type} {C : Ctx W} {x y z : W → ℕ}

def I (C : Ctx W) (x : W → ℕ) := N C x ∧ ∀ w, C.ok w → x w < lim (C.s w)
namespace I
theorem up {X} {p : W → X → Prop} {r : W → X → ℕ} (h : I C x) :
    I (C.push p r) fun w => x w.1 := ⟨h.1.up,fun _ hw => h.2 _ hw.1⟩
theorem weaken {P} (h : I C x) : I (C.assume P) x := ⟨h.1.weaken,fun _ hw => h.2 _ hw.1⟩
theorem last : I C.num Prod.snd := ⟨N.last,fun _ hw => hw.2⟩
theorem const (i) (hi : i ≤ 63) : I C (fun _ => i) := by
  have h (w) (hw : C.ok w) := big w hw
  exact ⟨N.const _ fun w hw => by have := h w hw; omega,
    fun w hw => by have := h w hw; change i < lim _; unfold lim; omega⟩
theorem zero : I C (fun _ => 0) := const 0 (by decide)
theorem obj (h : I C x) : T C (fun w => ord (x w)) := h.1
theorem eq (h : I C x) (k : I C y) : D C (fun w => x w = y w) := h.1.eq k.1
theorem lt (h : I C x) (k : I C y) : D C (fun w => x w < y w) := h.1.lt k.1
theorem le (h : I C x) (k : I C y) : D C (fun w => x w ≤ y w) := h.1.le k.1
theorem next (h : I C x) (k : I C y) : D C (fun w => y w = x w+1) := h.1.next k.1
end I

theorem D.el {F : W → ℕ → Prop} (hx : I C x)
    (h : D (C.num.assume (fun w => w.2 < x w.1)) (fun w => F w.1 w.2)) :
    D C fun w => ∃ i < x w, F w i := by
  have hh := D.guard (I.last.lt hx.up) h
  apply (D.en (F := fun w i => i < x w ∧ F w i) hh).iff
  intro w hw
  exact exists_congr fun i => and_iff_right_of_imp (fun h => h.1.trans (hx.2 _ hw))

theorem D.al {F : W → ℕ → Prop} (hx : I C x)
    (h : D (C.num.assume (fun w => w.2 < x w.1)) (fun w => F w.1 w.2)) :
    D C fun w => ∀ i < x w, F w i :=
  (D.el (F := fun w i => ¬F w i) hx h.not).not.iff fun _ _ => by simp

theorem I.of_graph {F : W → ℕ → Prop}
    (hb : ∀ w, C.ok w → x w < lim (C.s w))
    (he : ∀ w, C.ok w → ∀ i < lim (C.s w), F w i ↔ i = x w)
    (hd : D C.num fun w => F w.1 w.2) : I C x := by
  have h : D C.num fun w => w.2 = x w.1 := hd.iff fun _ hw => he _ hw.1 _ hw.2
  refine ⟨⟨fun w hw => ord_lt ((hb w hw).trans_le (Nat.sub_le _ 2)),?_⟩,hb⟩
  obtain ⟨f,hf⟩ := h
  have g : D C.new fun w => ∃ i < lim (C.s w.1), w.2 = ord i := by
    apply D.en
    exact T.new.up.eq I.last.obj
  have h' : D C.new fun w => f.sat (size (C.s w.1)) (w.2 :: C.a w.1) := ⟨f,fun _ _ => Iff.rfl⟩
  apply (g.and h').iff
  rintro ⟨w,u⟩ ⟨hw,hu⟩
  change (∃ i < lim (C.s w), u = ord i) ∧ f.sat _ (u :: C.a w) ↔ u = _
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,he'⟩
    exact congrArg ord ((hf (w,i) ⟨hw,hi⟩).mp he')
  · intro hu'
    change u = ord (x w) at hu'; subst u
    exact ⟨⟨_,hb w hw,rfl⟩,(hf (w,x w) ⟨hw,hb w hw⟩).mpr rfl⟩

abbrev Ctx.early (C : Ctx W) := C.push (fun w i => i < C.s w) (fun _ i => ord i)

theorem I.early : I C.early Prod.snd := by
  have h (w : W) (hw : C.ok w) (i : ℕ) (hi : i < C.s w) : i < lim (C.s w) := by
    have := big w hw;unfold lim;omega
  refine ⟨T.last (C := C) (r := fun _ i => ord i) ?_,fun _ hw => h _ hw.1 _ hw.2⟩
  exact fun _ _ _ hi => ord_lt (by omega)

theorem inner_le (s) : inner s ≤ size s := level_strict.monotone (Nat.sub_le _ 2)
theorem small_le {i s} (hi : i < s) : size i ≤ inner s :=
  level_strict.monotone (by unfold lim;omega : 2*i ≤ lim s)

theorem subset_bits {x M n : ℕ} (hx : x < M) :
    x < 2^n ↔ ∀ y < M, B x y → y < n := by
  constructor
  · intro h y _ hy
    by_contra! hn
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
      (h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn))).symm.trans hy)
  · intro h
    have H : x ≤ 2^n-1 := Nat.le_of_testBit fun i hi => by
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact h i ((mem_smaller hi).trans hx) hi
    have := Nat.two_pow_pos n
    omega

theorem list_get_lt {a N : ℕ} {l : Env} (h : ∀ u ∈ l, u < N) (hn : N ≤ level (a+1)) (j) :
    l.getD j 0 < level (a+1) := by
  rcases lt_or_ge j l.length with hj|hj
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    exact (h _ (List.getElem_mem hj)).trans_le hn
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none hj,Option.getD_none]
    exact level_strict (show 0 < a+1 by omega)

abbrev Input := ℕ × ℕ × ℕ

def inputs (L : ℕ) (hL : 33 ≤ L) : Ctx Input where
  s w := w.1
  k := 2
  a w := [ord w.2.1,w.2.2]
  ok w := L ≤ w.1 ∧ ord w.2.1 < size w.1 ∧ w.2.2 < size w.1
  big _ hw := hL.trans hw.1

open Form
def above (n : ℕ) : Form 2 := ex (num (2*n+1) 2)
theorem sat_above (n s a) : (above n).sat (size s) a ↔ n < s := by
  have he : ord (2*n+1) < size s ↔ n < s := ord_bound.trans (by omega)
  constructor
  · rintro ⟨u,hu,h⟩
    exact he.mp (((sat_num _ _ _ _ _ hu).mp h) ▸ hu)
  · intro h
    exact ⟨_,he.mpr h,(sat_num _ _ _ _ _ (he.mpr h)).mpr rfl⟩

end
end HFSplit.FO
