module

public import HFSplit.Effective

@[expose] public section

/-!
# Conventions for oracle computation

Here an oracle is a predicate on the numbers coding positive triples.
Program e on input x accepts if its ordinary partial procedure halts on
(x,σ) for some finite initial segment σ of the oracle. Set x = e for
`Jump`. `Halt` uses the empty oracle. This specifies the numbering used
throughout the change count. `TruthTable` produces its whole finite query
list before seeing any answers and a total Boolean output rule.
-/
/-!
Finite-string presentation of oracle computation. A program semidecides on an
oracle if it accepts some finite initial segment. The index is a mathlib
partial recursive code, on the pair (input, finite string). There is no
requirement to know the use in advance. For total decision procedures we
allow a bounded simulation on the supplied string, returning none on timeout.
-/
namespace HFSplit
open Primrec Nat.Partrec Nat.Partrec.Code
open Classical
noncomputable section

abbrev Oracle := ℕ → Prop
def bit (A : Oracle) (i : ℕ) := decide (A i)
def initial (A : Oracle) (n : ℕ) := (List.range n).map (bit A)
def empty : Oracle := fun _ => False

def Jump (A : Oracle) (e : ℕ) : Prop :=
  ∃ m, (eval (Denumerable.ofNat Code e) (Encodable.encode (e,initial A m))).Dom

def Halt := Jump empty

/-- A bounded decision procedure. Answers at any use must be sound.
The eventual output condition permits uniformly increasing time and use. -/
def Turing (A B : Oracle) : Prop :=
  ∃ f : ℕ × List Bool → Option Bool, Primrec f ∧
    (∀ x n b, f (x,initial B n) = some b → b = bit A x) ∧
    ∀ x, ∃ s, ∀ n ≥ s, f (x,initial B n) = some (bit A x)

def Strict (A B : Oracle) := Turing A B ∧ ¬ Turing B A

/-- The proofs below actually produce primitive recursive truth tables. -/
def TruthTable (A B : Oracle) : Prop :=
  ∃ (qs : ℕ → List ℕ) (out : ℕ × List Bool → Bool), Primrec qs ∧ Primrec out ∧
    ∀ e, out (e,(qs e).map (bit B)) = bit A e

theorem re_code {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ c : Code, ∀ x, (eval c (Encodable.encode x)).Dom ↔ p x := by
  unfold REPred Partrec at hp
  obtain ⟨c,hc⟩ := exists_code.mp hp
  refine ⟨c,fun x => ?_⟩
  rw [hc]
  simp [Part.dom_iff_mem, Part.mem_map_iff,Part.mem_assert_iff]

theorem re_to_halt {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ g : α → ℕ, Primrec g ∧ ∀ x, Halt (g x) ↔ p x := by
  obtain ⟨c,hc⟩ := re_code hp
  let g (x : α) := Encodable.encode (Code.comp c (Code.const (Encodable.encode x)))
  refine ⟨g,Primrec.encode.comp (primrec₂_comp.comp (Primrec.const c)
    (primrec_const.comp Primrec.encode)),fun x => ?_⟩
  have he (z : ℕ) : eval (Denumerable.ofNat Code (g x)) z = eval c (Encodable.encode x) := by
    simp [g,eval,eval_const,Bind.bind]
    exact Part.bind_some _ _
  simp only [Halt,Jump,he,hc,exists_const]

@[simp] theorem bit_empty (i) : bit empty i = false := decide_eq_false (fun h => h)

theorem empty_le (A) : Turing empty A :=
  ⟨fun _ => some false,Primrec.const _,by simp,fun _ => ⟨0,by simp⟩⟩

theorem re_le_halt {A} (hp : REPred A) : Turing A Halt := by
  obtain ⟨g,hg,h⟩ := re_to_halt hp
  refine ⟨fun p => p.2[g p.1]?,list_getElem?.comp snd (hg.comp fst),?_,?_⟩
  · intro x n b he
    by_cases hx : g x < n
    · simpa [initial,List.getElem?_range hx,bit,h] using he.symm
    · change (initial Halt n)[g x]? = some b at he
      rw [List.getElem?_eq_none (by simp [initial]; omega)] at he
      contradiction
  · intro x
    refine ⟨g x + 1,fun n hn => ?_⟩
    simp [initial,List.getElem?_range (show g x < n from hn),bit,h]

theorem le_empty {A} (h : Turing A empty) : ComputablePred A := by
  obtain ⟨f,hf,hs,ht⟩ := h
  have hi : Primrec (initial empty) := by
    have h : bit empty = fun _ => false := funext bit_empty
    unfold initial
    rw [h]
    exact list_map list_range (Primrec₂.const false)
  have H (b : Bool) : REPred (fun x => bit A x = b) := by
    have hp : PrimrecRel fun x n => f (x,initial empty n) = some b :=
      Primrec.eq.comp (hf.comp (Primrec.pair fst (hi.comp snd))) (Primrec.const _)
    apply (reExists hp).of_eq
    intro x
    constructor
    · rintro ⟨n,he⟩
      exact (hs x n b he).symm
    · intro he
      obtain ⟨s,h⟩ := ht x
      exact ⟨s,(h s le_rfl).trans (congrArg some he)⟩
  exact ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨(H true).of_eq (by simp [bit]),(H false).of_eq (by simp [bit])⟩

/-- Diagonalization for the finite-string universal oracle program. -/
theorem diagonal (A : Oracle) {p : ℕ × List Bool → Prop} (hp : REPred p)
    (h : ∀ e, (∃ n, p (e,initial A n)) ↔ ¬Jump A e) : False := by
  obtain ⟨c,hc⟩ := re_code hp
  let e := Encodable.encode c
  have he : Jump A e ↔ ¬Jump A e := by
    rw [← h]
    unfold Jump
    rw [show Denumerable.ofNat Code e = c from Denumerable.ofNat_encode c]
    exact exists_congr fun n => hc _
  exact (iff_not_self he)

/-- Simulate the finitely many parallel queries to B on a single prefix of A. -/
theorem incomplete {A B : Oracle} (h : TruthTable (Jump A) B) : ¬ Turing B A := by
  rintro ⟨f,hf,hs,ht⟩
  obtain ⟨qs,out,hq,ho,he⟩ := h
  let replies (p : ℕ × List Bool) := (qs p.1).map fun i => f (i,p.2)
  let read := fun v : Option Bool => v.getD false
  let ok (p : ℕ × List Bool) := (replies p).all Option.isSome = true ∧
    out (p.1,(replies p).map read) = false
  have hr : Primrec replies :=
    list_map (hq.comp fst) (hf.comp₂ (Primrec₂.pair.comp₂ .right (snd.comp₂ .left)))
  have hk : PrimrecPred ok :=
    (Primrec.eq.comp (list_all hr (option_isSome.comp₂ .right)) (Primrec.const true)).and
      (Primrec.eq.comp (ho.comp (Primrec.pair fst
        (list_map hr (option_getD.comp₂ .right (.const false))))) (Primrec.const false))
  apply diagonal A hk.computablePred.to_re
  intro e
  have aux (n : ℕ) (hn : ∀ i ∈ qs e, f (i,initial A n) = some (bit B i)) :
      ok (e,initial A n) ↔ ¬Jump A e := by
    have hrep : replies (e,initial A n) = (qs e).map (fun i => some (bit B i)) :=
      List.map_congr_left hn
    unfold ok
    rw [hrep]
    simp [List.map_map,Function.comp_def,read,he]
    simp [bit]
  constructor
  · rintro ⟨n,hn⟩
    apply (aux n ?_).mp hn
    intro i hi
    have hh := (List.all_eq_true.mp hn.1) _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hh
    exact hb.trans (congrArg some (hs i n b hb))
  · intro hn
    choose s h using ht
    let n := (qs e).toFinset.sup s
    exact ⟨n,(aux n fun i hi => h i n (Finset.le_sup (List.mem_toFinset.mpr hi))).mpr hn⟩

end
end HFSplit
