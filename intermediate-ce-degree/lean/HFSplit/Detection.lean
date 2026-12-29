module

public import HFSplit.Degrees
public import HFSplit.Split

@[expose] public section

/-!
# Relativization and the cut used in Lemmas 6 and 7

`domain i` codes the set V_(2i) itself. It is available as one element
in V_(2s) whenever i < s. Keep U in the last variable slot while adding
the atomic guard x ∈ U at every quantifier. `depth_rel` and `sat_rel`
allow one outer existential to share U with the stage test. `Separates d z`
says no positive position through z agrees at depth d+1 with one after z.
-/
namespace HFSplit

/-- Ackermann code of the *set* V_(2i), as opposed to its cardinality. -/
def domain (i : ℕ) := 2 ^ size i - 1

theorem domain_lt {i s} (h : i < s) : domain i < size s := by
  have hl : level (2*i+1) ≤ size s := level_strict.monotone (by omega : 2*i+1 ≤ 2*s)
  change 2 ^ size i ≤ size s at hl
  have := Nat.two_pow_pos (size i)
  unfold domain
  omega

namespace Form

/-- Reserve the last variable for the domain. -/
def rel {k : ℕ} (f : Form k) : Form (k+1) := match f with
  | bot => bot
  | eq i j => eq i.castSucc j.castSucc
  | mem i j => mem i.castSucc j.castSucc
  | neg p => neg p.rel
  | conj p q => conj p.rel q.rel
  | @ex n p => ex (conj (mem 0 (Fin.last (n+1))) p.rel)

theorem depth_rel {k} (p : Form k) : p.rel.depth = p.depth := by
  induction p <;> simp_all [depth,rel]

theorem sat_rel {k i s} (p : Form k) {a : Env} (ha : a.length = k) (hi : i < s) :
    p.rel.sat (size s) (a ++ [domain i]) ↔ p.sat (size i) a := by
  have hm : size i ≤ size s := level_strict.monotone (by omega : 2*i ≤ 2*s)
  induction p generalizing a with
  | bot => rfl
  | eq x y | mem x y =>
    have hx : x.val < a.length := ha.symm ▸ x.isLt
    have hy : y.val < a.length := ha.symm ▸ y.isLt
    simp only [rel,sat,Fin.val_castSucc,List.getD_eq_getElem?_getD,
      List.getElem?_append_left hx,List.getElem?_append_left hy]
  | neg p ih => exact not_congr (ih ha)
  | conj p q ih jh => exact and_congr (ih ha) (jh ha)
  | @ex n p ih =>
    have hl : (a ++ [domain i]).getD n 0 = domain i := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right ha.le,ha,Nat.sub_self]
      rfl
    have he (x) := ih (a := x::a) (by simp [ha])
    simp only [rel,sat,Fin.val_zero,Fin.val_last,List.getD_cons_succ,List.getD_cons_zero,
      hl]
    have hbit (x : ℕ) : (domain i).testBit x = true ↔ x < size i := by
      simp [domain,Nat.testBit_two_pow_sub_one]
    simp only [hbit]
    constructor
    · rintro ⟨x,_,hx,hp⟩; exact ⟨x,hx,(he x).mp hp⟩
    · rintro ⟨x,hx,hp⟩; exact ⟨x,hx.trans_le hm,hx,(he x).mpr hp⟩

end Form

def Separates (d t : ℕ) := ∀ n, 0 < n → n ≤ t → ∀ j > t, typ (d+1) n ≠ typ (d+1) j

end HFSplit
