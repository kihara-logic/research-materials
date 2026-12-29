module

public import V14.Base

@[expose] public section

/-!
# Reading a previous level by iteration

The formula in `D.iter14` asks for one row R with R[0]=∅, F relating
R[a] to R[a+1] for a < j, and R[j]=U. `rep` composes a fixed number of
steps. The number j of applications of the resulting operation can vary.
Induction forces every entry. For existence use `lemma9` once all entries
fit in V_(2s−1). The largest required earlier set is V_(2s−2) itself.

Use two power sets per step for V_(2i), one for V_H, and fixed blocks of
successors for the numerical arguments. An internal power set test is exact
because every subset of an ambient element is still in the ambient universe.
-/
namespace HFSplit.FO
open V14Audit Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {W : Type} {C : Ctx W} {x y z t : W → ℕ}

def get (s R i : ℕ) := V14Audit.read (lim s) R i
theorem top_eq {s} (hs : 33 ≤ s) : lim s + 2 = 2*s := by unfold lim;omega
theorem get_bit {s R} (hs : 33 ≤ s) (hr : R < size s) (i z) :
    (get s R i).testBit z = R.testBit (tag i z) :=
  read_all (a := lim s) (by rw [top_eq hs];exact hr) i z
theorem T.get (hr : T C x) (hi : N C y) : T C fun w => FO.get (C.s w) (x w) (y w) := by
  apply T.set (F := fun w j => B (x w) (tag (y w) j))
  · intro w hw
    exact (show FO.get _ _ _ < level (lim (C.s w)+1) from pack_lt _ _).trans_le
      (level_strict.monotone (by have := top_eq (big _ hw);omega : lim (C.s w)+1 ≤ 2*C.s w))
  · exact fun w hw z _ => Bool.eq_iff_iff.mp (get_bit (big _ hw) (hr.1 w hw) _ _)
  · have h : D C.new fun w => ∃ u < size (C.s w.1), tag (y w.1) w.2 = u ∧ B (x w.1) u := by
      apply D.ex;exact (D.tag hi.up.up T.new.up T.new).and (hr.up.up.bit T.new)
    exact h.iff fun w hw => ⟨by rintro ⟨_,_,rfl,hb⟩;exact hb,
      fun hb => ⟨_,(mem_smaller hb).trans (hr.1 _ hw.1),rfl,hb⟩⟩

def dom (i : ℕ) := 2^level i - 1
theorem dom_bit (i x) : B (dom i) x ↔ x < level i := by
  simp [B,dom,Nat.testBit_two_pow_sub_one]
theorem dom_lt {i a} : dom i < level a ↔ i < a := by
  have h : dom i + 1 = level (i+1) := by rw [dom,level_succ];have := Nat.two_pow_pos (level i);omega
  rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,h,level_strict.le_iff_le];rfl

def Power (M x y : ℕ) := ∀ z < M, B y z ↔ ∀ a < M, B z a → B x a
theorem D.power (hx : T C x) (hy : T C y) : D C fun w => Power (size (C.s w)) (x w) (y w) := by
  unfold Power;apply D.all;apply D.both (hy.up.bit T.new);apply D.all
  exact (T.new.up.bit T.new).imp (hx.up.up.bit T.new)
theorem power_iff {M n y} (hx : dom n < M) (hy : y < M) :
    Power M (dom n) y ↔ y = dom (n+1) := by
  have aux (z) (hz : z < M) : (∀ a < M, B z a → B (dom n) a) ↔ B (dom (n+1)) z := by
    simp only [dom_bit,level_succ,subset_bits hz]
  constructor
  · intro h;apply Nat.eq_of_testBit_eq;intro z;apply Bool.eq_iff_iff.mpr
    by_cases hz : z < M
    · exact (h z hz).trans (aux z hz)
    · have h1 : ¬ B y z := fun hb => hz ((mem_smaller hb).trans hy)
      have h2 : ¬ B (dom (n+1)) z := by
        intro hb; rw [dom_bit,level_succ] at hb;unfold dom at hx;omega
      exact iff_of_false h1 h2
  · rintro rfl z hz;exact (aux z hz).symm

abbrev Op := ℕ → ℕ → ℕ → Prop
def Defined (F : Op) := ∀ {U : Type} {A : Ctx U} {u v}, T A u → T A v →
    D A fun w => F (size (A.s w)) (u w) (v w)
def rep (F : Op) : ℕ → Op
  | 0 => fun _ x y => y = x
  | n+1 => fun M x y => ∃ z < M, rep F n M x z ∧ F M z y

theorem Defined.repD {F} (h : Defined F) (k) : Defined (rep F k) := by
  induction k with
  | zero => exact fun hx hy => hy.eq hx
  | succ n ih =>
    intro U A u v hu hv
    simp only [rep]; apply D.ex;exact (ih hu.up T.new).and (h T.new hv.up)

theorem rep_iff {F : Op} {f : ℕ → ℕ} (hm : Monotone f)
    (h : ∀ {M i y}, f i < M → y < M → (F M (f i) y ↔ y = f (i+1)))
    {k M x y} (_hx : f x < M) (hy : y < M) : rep F k M (f x) y ↔ y = f (x+k) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    constructor
    · rintro ⟨z,hz,hr,hs⟩
      obtain rfl := (ih hz).mp hr
      exact (h hz hy).mp hs
    · intro he
      have hz := (hm (Nat.le_succ (x+k))).trans_lt (he ▸ hy : f (x+k+1) < M)
      exact ⟨_,hz,(ih hz).mpr rfl,(h hz hy).mpr he⟩

def Iter14 (F : Op) (s j U : ℕ) :=
  ∃ R < size s, get s R 0 = 0 ∧
    (∀ i < j, F (size s) (get s R i) (get s R (i+1))) ∧ get s R j = U
theorem D.iter14 {F} (hf : Defined F) (hj : I C x) (hu : T C y) :
    D C fun w => Iter14 F (C.s w) (x w) (y w) := by
  unfold Iter14;apply D.ex;apply D.and ((T.new.get N.zero).eq T.zero)
  apply D.and
  · apply D.al hj.up
    apply hf (T.new.up.weaken.get N.last.weaken)
    apply T.get T.new.up.weaken
    apply N.succ N.last.weaken
    intro w hw
    have ht := hj.2 _ hw.1.1.1
    have h := hw.2
    change w.2+1 < 2*C.s w.1.1
    unfold lim at ht;omega
  · exact (T.new.get hj.1.up).eq hu.up

theorem iter14_iff {F : Op} {f : ℕ → ℕ} (hf : f 0 = 0)
    (he : ∀ {M i y}, f i < M → y < M → (F M (f i) y ↔ y = f (i+1)))
    {s j U} (hs : 33 ≤ s) (hj : j < lim s)
    (fit : U = f j → ∀ i ≤ j, f i < level (lim s+1)) :
    Iter14 F s j U ↔ U = f j := by
  have le : level (lim s+1) ≤ size s := level_strict.monotone
    (by have := top_eq hs;omega : lim s+1 ≤ 2*s)
  constructor
  · rintro ⟨R,_,h0,h,rfl⟩
    have hb (i) : get s R i < size s := lt_of_lt_of_le (pack_lt _ _) le
    suffices ∀ i ≤ j, get s R i = f i from this j le_rfl
    intro i hi;induction i with
    | zero => exact h0.trans hf.symm
    | succ i ih =>
      have hr := ih (by omega)
      have ht := h i hi
      rw [hr] at ht
      exact (he (hr ▸ hb i) (hb _) ).mp ht
  · intro hu
    obtain ⟨R,hr,hR⟩ := (lemma9 (by unfold lim;omega : 3 ≤ lim s) hj
      (fun i : Fin (j+1) => f i)).mp (fun i => fit hu _ (Nat.le_of_lt_succ i.isLt))
    have hh (i) (hi : i ≤ j) : get s R i = f i := hR ⟨i,Nat.lt_succ_of_le hi⟩
    rw [top_eq hs] at hr
    refine ⟨R,hr,(hh 0 (by omega)).trans hf,?_,(hh _ le_rfl).trans hu.symm⟩
    intro i hi;rw [hh i hi.le,hh (i+1) hi]
    exact (he ((fit hu _ hi.le).trans_le le) ((fit hu _ hi).trans_le le)).mpr rfl

theorem D.dom14 (d : ℕ) (hj : I C x) (hu : T C y)
    (h : ∀ w, C.ok w → d*x w ≤ lim (C.s w)) :
    D C fun w => y w = dom (d*x w) := by
  apply (D.iter14 (Defined.repD (F := Power) (fun a b => D.power a b) d) hj hu).iff
  intro w hw
  have hm : Monotone dom := by
    intro i j hij;unfold dom
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (level_strict.monotone hij)) _
  apply iter14_iff (f := fun i => dom (d*i)) (by simp [dom,level_zero]) _ (big _ hw) (hj.2 _ hw)
  · intro _ i hi;exact dom_lt.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ hi).trans (h _ hw)))
  · intro M i u ha hb;rw [Nat.mul_succ];exact rep_iff hm power_iff ha hb

theorem T.past14 (hj : I C x) (h : ∀ w, C.ok w → x w < C.s w) :
    T C fun w => domain (x w) :=
  ⟨fun _ hw => domain_lt (h _ hw),D.dom14 2 hj.up T.new
    fun _ hw => by have := h _ hw.1;simp only [lim,Ctx.new,Ctx.push];omega⟩

theorem D.in14 (hj : I C x) (h : ∀ w, C.ok w → x w < C.s w) (hu : T C y) :
    D C fun w => y w < level (x w) := by
  have hd : T C fun w => dom (1*x w) :=
    ⟨fun w hw => dom_lt.mpr (by have := h _ hw;omega),
     D.dom14 1 hj.up T.new fun w hw => by have := h _ hw.1;have := big _ hw.1;simp only [lim,Ctx.new,Ctx.push];omega⟩
  exact (hd.bit hu).iff fun _ _ => by rw [dom_bit,one_mul]

theorem I.scale14 (d : ℕ) (hx : I C x) (h : ∀ w, C.ok w → d*x w < lim (C.s w)) :
    I C fun w => d*x w := by
  apply I.of_graph (F := fun w i => Iter14 (rep Step d) (C.s w) (x w) (ord i)) h
  · intro w hw i hi
    refine Iff.trans ?_ ord_strict.injective.eq_iff
    apply iter14_iff (f := fun j => ord (d*j)) (by simp [ord]) _ (big _ hw) (hx.2 _ hw)
    · intro _ j hj;exact ord_lt (by have := (Nat.mul_le_mul_left d hj).trans_lt (h w hw);omega)
    · intro M j u ha hb;rw [Nat.mul_succ];exact rep_iff ord_strict.monotone
        (fun hx hy => step_ord hy hx) ha hb
  · exact D.iter14 (Defined.repD (F := Step) (fun a b => D.step a b) d) hx.up I.last.obj

theorem I.inc14 (hx : I C x) (h : ∀ w, C.ok w → x w + 1 < lim (C.s w)) :
    I C fun w => x w+1 :=
  ⟨hx.1.succ (fun _ hw => (h _ hw).trans_le (Nat.sub_le _ _)),h⟩

end
end HFSplit.FO
