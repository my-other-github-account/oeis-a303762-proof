import Mathlib
namespace A303762Cert
/-- Concatenate a high chunk to a bounded low chunk. -/
def cat4 (m a b : Nat) := 2^m*b+a
theorem cat_mod {m a : Nat} (ha : a<2^m) (b : Nat) : cat4 m a b % 2^m = a := by simp [cat4,Nat.add_mod, Nat.mod_eq_of_lt ha]
theorem cat_div {m a : Nat} (ha : a<2^m) (b : Nat) : cat4 m a b / 2^m = b := by simp [cat4, Nat.mul_add_div (by positivity : 0<2^m),Nat.div_eq_of_lt ha]
theorem cat_xor {m a c : Nat} (ha : a<2^m) (hc : c<2^m) (b d : Nat) :
 (cat4 m a b ^^^ cat4 m c d) = cat4 m (a^^^c) (b^^^d) := by
  let x := cat4 m a b ^^^ cat4 m c d
  have hm : x%2^m = a^^^c := by simp only [x,Nat.xor_mod_two_pow,cat_mod ha,cat_mod hc]
  have hd : x/2^m = b^^^d := by simp only [x,Nat.xor_div_two_pow,cat_div ha,cat_div hc]
  change x = _; unfold cat4; rw [← hm,← hd,Nat.add_comm,Nat.mod_add_div]
theorem cat_and {m a c : Nat} (ha : a<2^m) (hc : c<2^m) (b d : Nat) :
 (cat4 m a b &&& cat4 m c d) = cat4 m (a&&&c) (b&&&d) := by
  let x := cat4 m a b &&& cat4 m c d
  have hm : x%2^m = a&&&c := by simp only [x,Nat.and_mod_two_pow,cat_mod ha,cat_mod hc]
  have hd : x/2^m = b&&&d := by simp only [x,Nat.and_div_two_pow,cat_div ha,cat_div hc]
  change x = _; unfold cat4; rw [← hm,← hd,Nat.add_comm,Nat.mod_add_div]
theorem cat_eq {m a c : Nat} (ha : a<2^m) (hc : c<2^m) (b d : Nat) :
 cat4 m a b = cat4 m c d ↔ a=c ∧ b=d := by
  constructor
  · intro h; exact ⟨(cat_mod ha b).symm.trans ((congrArg (· % 2^m) h).trans (cat_mod hc d)),(cat_div ha b).symm.trans ((congrArg (· / 2^m) h).trans (cat_div hc d))⟩
  · rintro ⟨rfl,rfl⟩;rfl
theorem cat_lt {m a c : Nat} (ha : a<2^m) (hc : c<2^m) (b d : Nat) :
 cat4 m a b < cat4 m c d ↔ b<d ∨ b=d ∧ a<c := by
  unfold cat4; rcases lt_trichotomy b d with h|rfl|h
  · have := Nat.mul_le_mul_left (2^m) (Nat.succ_le_iff.mpr h); rw [Nat.mul_succ] at this; omega
  · simp
  · have := Nat.mul_le_mul_left (2^m) (Nat.succ_le_iff.mpr h); rw [Nat.mul_succ] at this; omega
def pop4 (x : Nat) := x.bitIndices.length
private theorem pop2 (x r : Nat) (hr : r<2) : pop4 (2*x+r) = pop4 x+r := by
  interval_cases r <;> simp [pop4]
theorem cat_pop {m a : Nat} (ha : a<2^m) (b : Nat) : pop4 (cat4 m a b) = pop4 a + pop4 b := by
  induction m generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst a; simp [cat4,pop4]
  | succ m ih =>
    have hh : a/2<2^m := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using ha)
    have e : cat4 (m+1) a b = 2*cat4 m (a/2) b + a%2 := by
      unfold cat4; rw [pow_succ]; have he := Nat.mod_add_div a 2; nlinarith
    rw [e,pop2 _ _ (Nat.mod_lt _ (by decide)),ih hh]
    have hc := pop2 (a/2) (a%2) (Nat.mod_lt _ (by decide)); rw [show 2*(a/2)+a%2=a by omega] at hc; omega
end A303762Cert
