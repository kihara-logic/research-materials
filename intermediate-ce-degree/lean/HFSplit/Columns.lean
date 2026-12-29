module

public import HFSplit.Numbers

@[expose] public section

/-!
# Defining tags inside the ambient structure

Use extensionality to specify a set by its members (`T.set`), with a separate
proof that it exists at the required height. `D.tag` implements the two
cases of `HFSplit.tag` in the membership language. The reader `T.get` in
V14/Iter.lean uses this to retrieve an entry without assuming a canonical row.
-/
namespace HFSplit.FO
open Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {W : Type} {C : Ctx W} {x y z : W → ℕ}

def base (s : ℕ) := 2*s-3
theorem rankEq {s} (hs : 33 ≤ s) : base s+1 = lim s ∧ base s+3 = 2*s := by
  unfold base lim; omega

theorem D.prev {j : ℕ → ℕ} (h : ∀ w, C.ok w → j (C.s w)+1 = lim (C.s w))
    (hx : T C x) : D C fun w => x w < level (j (C.s w)) := by
  have H : D C fun w => ∃ u < size (C.s w), u < inner (C.s w) ∧ B u (x w) := by
    apply D.ex
    exact T.new.inner.and (T.new.bit hx.up)
  apply H.iff
  intro w hw
  rw [chain,h w hw]
  have hh : inner (C.s w) ≤ size (C.s w) := level_strict.monotone (Nat.sub_le _ 2)
  exact ⟨by rintro ⟨u,_,hu,hb⟩; exact ⟨u,hu,hb⟩,
    by rintro ⟨u,hu,hb⟩; exact ⟨u,hu.trans_le hh,hu,hb⟩⟩

theorem T.inBase (hx : T C x) : D C fun w => x w < level (FO.base (C.s w)) :=
  D.prev (fun w hw => (rankEq (big w hw)).1) hx

theorem T.set {F : W → ℕ → Prop}
    (hb : ∀ w, C.ok w → x w < size (C.s w))
    (he : ∀ w, C.ok w → ∀ i < size (C.s w), B (x w) i ↔ F w i)
    (hf : D C.new (fun w => F w.1 w.2)) : T C x := by
  refine ⟨hb,?_⟩
  have h : D C.new fun w => ∀ i < size (C.new.s w), B w.2 i ↔ F w.1 i := by
    apply D.all
    obtain ⟨f,h⟩ := hf
    apply D.both (T.new.up.bit T.new)
    refine ⟨ren (Fin.cases (0 : Fin (C.k+2)) fun i => i.succ.succ) f,?_⟩
    rintro ⟨⟨w,u⟩,v⟩ ⟨⟨hw,_⟩,hv⟩
    apply Iff.trans _ (h (w,v) ⟨hw,hv⟩)
    apply ren_sat
    intro i
    cases i using Fin.cases <;> rfl
  apply h.iff
  intro w hw
  exact ⟨fun H => hf_ext hw.2 (hb _ hw.1) fun i hi => (H i hi).trans (he _ hw.1 i hi).symm,
    fun H i hi => by rw [H]; exact he _ hw.1 i hi⟩

theorem T.marker : T C (fun _ => 2) := by
  have h1 : N C (fun _ => 1) := N.const 1 fun w hw => by have := big w hw; omega
  apply T.set (F := fun _ i => ord 1 = i)
  · intro w hw
    have := big w hw
    exact (show 2 < level 3 by decide).trans_le (level_strict.monotone (by omega : 3 ≤ 2*C.s w))
  · intro _ _ i _
    change ((2^1 : ℕ).testBit i = true ↔ 1 = i)
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact h1.obj.up.eq T.new

theorem D.tag (hi : N C x) (hz : T C y) (hu : T C z) :
    D C fun w => HFSplit.tag (x w) (y w) = z w := by
  have h : D C fun w => ∀ v < size (C.s w),
      B (z w) v ↔ ord (x w) = v ∨ y w = v ∨ (B (ord (x w)) (y w) ∧ 2 = v) := by
    apply D.all
    exact (hu.up.bit T.new).both ((hi.obj.up.eq T.new).or
      ((hz.up.eq T.new).or ((hi.obj.bit hz).up.and (T.marker.eq T.new))))
  apply h.iff
  intro w hw
  constructor
  · intro ht
    apply Nat.eq_of_testBit_eq
    intro v
    apply Bool.eq_iff_iff.mpr
    rw [bit_tag]
    by_cases hv : v < size (C.s w)
    · exact (ht v hv).symm
    have h1 : ord (x w) < size (C.s w) := hi.1 w hw
    have h2 := hz.1 w hw
    have h3 : 2 < size (C.s w) := (T.marker (C := C)).1 w hw
    exact ⟨by rintro (h'|h'|⟨_,h'⟩) <;> omega,fun hh => (hv ((mem_smaller hh).trans (hu.1 w hw))).elim⟩
  · intro he v _
    rw [← he]; exact bit_tag _ _ _

theorem D.finite {b : ℕ} {F : W → Fin b → Prop} (h : ∀ i, D C (fun w => F w i)) :
    D C fun w => ∃ i, F w i := by
  classical
  suffices ∀ S : Finset (Fin b), D C fun w => ∃ i ∈ S, F w i by
    exact (this Finset.univ).iff fun w _ => by simp
  intro S
  induction S using Finset.induction_on with
  | empty => exact (D.const False).iff fun _ _ => by simp
  | @insert i S _ ih => exact ((h i).or ih).iff fun _ _ => by simp

end
end HFSplit.FO
