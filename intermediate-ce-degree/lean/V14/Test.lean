module

public import V14.Compile

@[expose] public section

/-!
# Lemma 6. Which parameters must fit in V_H?

The outer test always chooses D = V_(2t) and U = V_(2i) with 1 ≤ i ≤ t < s,
t ≥ 64 and H = ⌊t/16⌋. In both cases `close` binds a tuple of n witnesses.

* In `test1` for Lemma 7 the matrix sees only (e,w). The choice i=t
  is allowed. This lets the last newly seen type delay the first success.
* In `test2` for Proposition 11 the matrix sees (e,i,w). The extra
  requirement i < H is essential to this version of (2).

`σ1` and `σ2` select the corresponding variables in an environment with w
first, followed by e,i,t,H. `inspect1` and `inspect2` prove the required
semantics. Insert the input numeral and apply `lemma6` from Observation.lean.
The constants `c1` and `c2` use the depths of these actual tests.
-/
namespace V14Audit
open HFSplit
set_option maxHeartbeats 1200000

def env2 {n} (e i : ℕ) (w : Fin n → ℕ) : Fin (n+2) → ℕ :=
  Fin.cons (ord e) (Fin.cons (ord i) w)

def J2 {n} (p : BF (n+2)) (e i t : ℕ) :=
  64 ≤ t ∧ ∃ w : Fin n → ℕ, (∀ j, env2 e i w j < level (t/16)) ∧
    p.sat (fun _ => True) (stage t) (env2 e i w)

theorem event2_iff {n} (p : BF (n+2)) (e i t) : J2 p e i t ↔
    64 ≤ t ∧ e < t/16 ∧ i < t/16 ∧ ∃ w : Fin n → ℕ, Fit t w ∧
      p.sat (fun x => x < level (t/16)) (stage t) (env2 e i w) := by
  constructor
  · rintro ⟨ht,w,hw,h⟩
    exact ⟨ht,ord_mem.mp (hw 0),ord_mem.mp (hw (Fin.succ 0)),w,
      fun j => by simpa [env2] using hw j.succ.succ,
      (absolute p hw (A := stage t) (B := stage t) (fun _ _ _ _ => Iff.rfl)).mpr h⟩
  · rintro ⟨ht,he,hi,w,hw,h⟩
    have hh : ∀ j, env2 e i w j < level (t/16) := by
      intro j;cases j using Fin.cases with
      | zero => exact ord_lt he
      | succ j => cases j using Fin.cases with
        | zero => exact ord_lt hi
        | succ j => simpa [env2] using hw j
    exact ⟨ht,w,hh,(absolute p hh (A := stage t) (B := stage t)
      (fun _ _ _ _ => Iff.rfl)).mp h⟩

namespace Library
variable (L : Library)
def lastArg (n) (d : Fin 4) : Fin (n+4) := Fin.natAdd n d
def headArg {n} (d : Fin n) : Fin (n+4) := Fin.castAdd 4 d
def σ1 (n) : Fin (n+1) → Fin (n+4) := Fin.cases (lastArg n 0) headArg
def σ2 (n) : Fin (n+2) → Fin (n+4) := Fin.cases (lastArg n 0) (Fin.cases (lastArg n 1) headArg)
def args {n} (w : Fin n → ℕ) (e i t) := List.ofFn w ++ [ord e,ord i,ord t,ord (t/16)]
theorem argTail {n} (w : Fin n → ℕ) (e i t) (d) :
    (args w e i t).getD (lastArg n d) 0 = [ord e,ord i,ord t,ord (t/16)].getD d 0 := by
  simp only [args,lastArg,Fin.val_natAdd,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)];simp
theorem argHead {n} (w : Fin n → ℕ) (e i t) (d) :
    (args w e i t).getD (headArg d) 0 = w d := by
  simp only [args,headArg,Fin.val_castAdd,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp)];simp

def test1 {n} (p : BF (n+1)) := L.stageTest n (L.verify p (lastArg n 2) (lastArg n 3) (σ1 n))
def test2 {n} (p : BF (n+2)) := L.stageTest n (L.verify p (lastArg n 2) (lastArg n 3) (σ2 n))

theorem inspect1 {n} (p : BF (n+1)) :
    Inspects (fun e _ t => J (semantic p) e t) (L.test1 p) := by
  apply L.stageTest_spec
  apply L.wrap_spec _ (by rintro _ _ _ ⟨_,h,_,_⟩;exact h)
  -- i is needed to identify U, but the verifier reads no i-slot.
  intro s e i t ht hs he _
  rw [closed]
  have aux (w : Fin n → ℕ) (hw : ∀ j, w j < size s) :=
    L.verified p ht hs (lastArg n 2) (lastArg n 3) (σ1 n) (a := args w e i t) (v := env e w)
      (argTail w e i t 2) (argTail w e i t 3) (by
        intro j;cases j using Fin.cases with
        | zero => exact argTail w e i t 0
        | succ j => simpa [σ1,env] using argHead w e i t j)
      (by intro j;cases j using Fin.cases <;> simp [env,he,hw])
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨ha,hb⟩ := (aux w hw).mp h
    exact ⟨w,ht,height_iff.mpr ha,hb⟩
  · rintro ⟨w,_,hp,h⟩
    have ha := height_iff.mp (show height e w ≤ t/16 from hp)
    have hw (j) : w j < size s := by
      have hv : w j < level (t/16) := by simpa [env] using ha j.succ
      exact hv.trans_le (level_strict.monotone (by omega : t/16 ≤ 2*s))
    exact ⟨w,hw,(aux w hw).mpr ⟨ha,h⟩⟩

theorem inspect2 {n} (p : BF (n+2)) : Inspects (J2 p) (L.test2 p) := by
  apply L.stageTest_spec
  apply L.wrap_spec _ (fun _ _ _ h => h.1)
  intro s e i t ht hs he hi
  rw [closed]
  -- i fits in the ambient universe. The stronger i < H is tested
  -- by verified through the second slot, exactly as in (2).
  have hi' : ord i < size s := ord_lt (by omega : i < 2*s)
  have aux (w : Fin n → ℕ) (hw : ∀ j, w j < size s) :=
    L.verified p ht hs (lastArg n 2) (lastArg n 3) (σ2 n) (a := args w e i t) (v := env2 e i w)
      (argTail w e i t 2) (argTail w e i t 3) (by
        intro j;cases j using Fin.cases with
        | zero => exact argTail w e i t 0
        | succ j => cases j using Fin.cases with
          | zero => exact argTail w e i t 1
          | succ j => simpa [σ2,env2] using argHead w e i t j)
      (by
        intro j;cases j using Fin.cases with
        | zero => exact he
        | succ j => cases j using Fin.cases <;> simp [env2,hi',hw])
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨ht,w,(aux w hw).mp h⟩
  · rintro ⟨_,w,ha,h⟩
    have hw (j : Fin n) : w j < size s := by
      have hv : w j < level (t/16) := by simpa [env2] using ha j.succ.succ
      exact hv.trans_le (level_strict.monotone (by omega : t/16 ≤ 2*s))
    exact ⟨w,hw,(aux w hw).mpr ⟨ha,h⟩⟩

def c1 {n} (p : BF (n+1)) := 2 + (L.test1 p).depth
def c2 {n} (p : BF (n+2)) := 2 + (L.test2 p).depth

theorem lemma6a {n} (p : BF (n+1)) : Detect (semantic p) (L.c1 p) :=
  fromInspection (L.inspect1 p)
theorem lemma6b {n} (p : BF (n+2)) : OneMore (J2 p) (L.c2 p) :=
  lemma6 (L.inspect2 p) fun e i t h => ((event2_iff p e i t).mp h).2.1.le

end Library

theorem lemma6_total : ∃ L : Library,
    (∀ n (p : BF (n+1)), Detect (semantic p) (L.c1 p)) ∧
    (∀ n (p : BF (n+2)), OneMore (J2 p) (L.c2 p)) := by
  obtain ⟨L⟩ := library
  exact ⟨L,fun _ => L.lemma6a,fun _ => L.lemma6b⟩

theorem lemma7_total {n} (p : BF (n+1)) :
    ∃ c, ∀ e d t, e+c ≤ d → (∃ l, d = 2*l+1) → J (semantic p) e t →
      ∃ w, works (semantic p) e t w ∧ ∀ u ≥ t, types d t = types d u → works (semantic p) e u w := by
  obtain ⟨L⟩ := library
  exact ⟨L.c1 p,fun _ _ _ => lemma7 (L.lemma6a p)⟩
end V14Audit
