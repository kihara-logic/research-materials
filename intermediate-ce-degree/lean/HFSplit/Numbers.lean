module

public import HFSplit.Context

@[expose] public section

/-!
# Numerical variables inside V_(2s)

Recognize ordinals by transitivity of the set and of all its members.
`ordinal_iff` identifies these objects with `ord n`. Their order is membership.
For use as row indices `D.en` also imposes n < lim s = 2s−2. Keeping these
two tests separate lets us name 64 even when it lies outside the row range.
-/
namespace HFSplit.FO
open Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {W : Type} {C : Ctx W} {x y z : W → ℕ}

def lim (s : ℕ) := 2*s-2
def inner (s : ℕ) := level (lim s)

theorem big (w : W) (h : C.ok w) : 33 ≤ C.s w := C.big w h

theorem ord_bound {i j} : ord i < level j ↔ i < j := by
  refine ⟨?_,ord_lt⟩
  have h (n) : level n ≤ ord n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [level_succ]
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ih)
      by_contra! ht
      have hh := (bit_ord_succ n (ord n)).mpr (Or.inr rfl)
      rw [Nat.testBit_lt_two_pow ht] at hh
      contradiction
  exact fun ht => level_strict.lt_iff_lt.mp ((h i).trans_lt ht)

theorem N.bound (h : N C x) (w) (hw : C.ok w) : x w < 2*C.s w :=
  ord_bound.mp (h.1 w hw)

theorem N.obj (h : N C x) : T C (fun w => ord (x w)) := h
theorem N.zero : N C (fun _ => 0) := N.const _ fun w hw => by have := big w hw; omega
theorem T.zero : T C (fun _ => 0) := N.zero.obj

theorem chain {i j : ℕ} : i < level j ↔ ∃ u < level (j+1), B u i := by
  rw [level_succ]
  constructor
  · intro h; exact ⟨2^i,Nat.pow_lt_pow_right (by decide) h,Nat.testBit_two_pow_self⟩
  · rintro ⟨u,hu,h⟩
    by_contra! hi
    have := Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
    exact Bool.false_ne_true (this.symm.trans h)

theorem T.inner (hx : T C x) : D C (fun w => x w < FO.inner (C.s w)) := by
  let P := fun w => ∃ u < size (C.s w), ∃ v < size (C.s w), B u v ∧ B v (x w)
  have e : D C P := by
    unfold P
    apply D.ex
    apply D.ex
    exact (T.new.up.bit T.new).and (T.new.bit hx.up.up)
  apply e.iff
  intro w hw
  have hs := big w hw
  unfold P FO.inner
  rw [chain]
  have h0 : 2*C.s w = lim (C.s w)+1+1 := by unfold lim; omega
  unfold size
  rw [h0]
  constructor
  · rintro ⟨u,hu,v,_,huv,hv⟩
    exact ⟨v,chain.mpr ⟨u,hu,huv⟩,hv⟩
  · rintro ⟨v,hv,h⟩
    obtain ⟨u,hu,he⟩ := chain.mp hv
    exact ⟨u,hu,v,(mem_smaller he).trans hu,he,h⟩

def Step (M x y : ℕ) := ∀ z < M, B y z ↔ B x z ∨ z = x

theorem D.step (hx : T C x) (hy : T C y) :
    D C fun w => Step (size (C.s w)) (x w) (y w) := by
  unfold Step
  apply D.all
  exact (hy.up.bit T.new).both ((hx.up.bit T.new).or (T.new.eq hx.up))

theorem step_ord {M v n} (hv : v < M) (hn : ord n < M) :
    Step M (ord n) v ↔ v = ord (n+1) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro z
    apply Bool.eq_iff_iff.mpr
    rw [bit_ord_succ]
    by_cases hz : z < M
    · exact h z hz
    · exact ⟨fun hh => (hz ((mem_smaller hh).trans hv)).elim,fun hh => by
        rcases hh with hh|rfl
        · exact (hz ((mem_smaller hh).trans hn)).elim
        · exact (hz hn).elim⟩
  · rintro rfl z _; exact bit_ord_succ _ _

theorem N.next (hx : N C x) (hy : N C y) : D C (fun w => y w = x w + 1) :=
  (D.step hx.obj hy.obj).iff fun w hw =>
    (step_ord (hy.1 w hw) (hx.1 w hw)).trans ord_strict.injective.eq_iff

/-- Transitivity in the ambient structure, whose domain is [0,M). -/
def TransSet (M x : ℕ) := ∀ y < M, B x y → ∀ z < M, B y z → B x z

/-- The finite von Neumann ordinals as defined in §4. -/
def Ordinal (M x : ℕ) := TransSet M x ∧ ∀ y < M, B x y → TransSet M y

theorem ordinal_iff {M u} (hu : u < M) : Ordinal M u ↔ ∃ n, u = ord n := by
  have tr (n) : TransSet M (ord n) := by
    intro y _ hy z _ hz
    obtain ⟨j,hj,rfl⟩ := (bit_ord _ _).mp hy
    obtain ⟨i,hi,rfl⟩ := (bit_ord _ _).mp hz
    exact (bit_ord _ _).mpr ⟨i,hi.trans hj,rfl⟩
  constructor
  · intro h
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      have child (y) (hy : B u y) : ∃ n, y = ord n := by
        have hlt := mem_smaller hy
        have hm := hlt.trans hu
        exact ih y hlt hm ⟨h.2 y hm hy,fun z hz hz' => h.2 z hz (h.1 y hm hy z hz hz')⟩
      have bound : ∃ n, ∀ i, B u (ord i) → i < n :=
        ⟨u,fun i hi => (ord_strict.id_le i).trans_lt (mem_smaller hi)⟩
      let n := Nat.find bound
      refine ⟨n,?_⟩
      apply Nat.eq_of_testBit_eq
      intro y;apply Bool.eq_iff_iff.mpr
      rw [bit_ord]
      constructor
      · intro hy
        obtain ⟨i,rfl⟩ := child y hy
        exact ⟨i,Nat.find_spec bound i hy,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        by_contra no
        apply (Nat.find_min bound hi)
        intro j hj
        rcases lt_trichotomy j i with lt|rfl|gt
        · exact lt
        · exact (no hj).elim
        · have ij := (bit_ord j (ord i)).mpr ⟨i,gt,rfl⟩
          have hm := (mem_smaller hj).trans hu
          exact (no (h.1 _ hm hj _ ((mem_smaller ij).trans hm) ij)).elim
  · rintro ⟨n,rfl⟩
    refine ⟨tr n,?_⟩
    intro y _ hy
    obtain ⟨i,_,rfl⟩ := (bit_ord _ _).mp hy
    exact tr i

abbrev Ctx.num (C : Ctx W) :=
  C.push (fun w i => i < lim (C.s w)) (fun _ i => ord i)
theorem N.last : N C.num Prod.snd :=
  T.last (C := C) (r := fun _ i => ord i) fun _ _ _ h =>
    ord_lt (h.trans_le (Nat.sub_le _ 2))

theorem T.transSet (hx : T C x) : D C fun w => TransSet (size (C.s w)) (x w) := by
  unfold TransSet
  apply D.all;apply D.imp (hx.up.bit T.new);apply D.all
  exact (T.new.up.bit T.new).imp (hx.up.up.bit T.new)

theorem T.ordinal (hx : T C x) : D C fun w => Ordinal (size (C.s w)) (x w) := by
  apply D.and hx.transSet;apply D.all
  exact (hx.up.bit T.new).imp T.new.transSet

theorem D.en {F : W → ℕ → Prop} (h : D C.num (fun w => F w.1 w.2)) :
    D C fun w => ∃ i < lim (C.s w), F w i := by
  refine D.some (fun _ i => ord i) (fun _ _ _ hi => ord_lt (hi.trans_le (Nat.sub_le _ 2))) ?_ h
  apply (T.new.ordinal.and T.new.inner).iff
  intro w hw
  rw [ordinal_iff (show w.2 < size (C.new.s w) from hw.2)]
  constructor
  · rintro ⟨⟨n,he⟩,hi⟩
    exact ⟨n,ord_bound.mp (he ▸ hi),he⟩
  · rintro ⟨n,hi,he⟩
    exact ⟨⟨n,he⟩,he.symm ▸ ord_lt hi⟩

theorem D.an {F : W → ℕ → Prop} (h : D C.num (fun w => F w.1 w.2)) :
    D C fun w => ∀ i < lim (C.s w), F w i :=
  (D.en (F := fun w i => ¬F w i) h.not).not.iff fun _ _ => by simp

theorem N.succ (hx : N C x) (h : ∀ w, C.ok w → x w + 1 < 2*C.s w) :
    N C (fun w => x w + 1) :=
  ⟨fun w hw => ord_lt (h w hw), (D.step hx.obj.up T.new).iff fun _ hw =>
    step_ord hw.2 (hx.1 _ hw.1)⟩

end
end HFSplit.FO
