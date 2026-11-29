import Mathlib
namespace A303762Cert
abbrev Digit4 := Fin 4
def digits4 : ℕ → ℕ → List Digit4
  | 0,_ => []
  | n+1,x => Fin.ofNat 4 x :: digits4 n (x/4)
def eval4 : List Digit4 → ℕ
  | [] => 0
  | d::ds => d.val + 4*eval4 ds
@[simp] theorem digs_len (n x) : (digits4 n x).length = n := by induction n generalizing x <;> simp [digits4, *]
theorem eval_digs {n x} (h : x<4^n) : eval4 (digits4 n x) = x := by
  induction n generalizing x with
  | zero => simp [digits4,eval4] at *;omega
  | succ n ih =>
    rw [digits4,eval4,ih (by rw [pow_succ] at h; exact (Nat.div_lt_iff_lt_mul (by decide : 0<4)).mpr h)]
    exact Nat.mod_add_div _ _
theorem digs_eval (w : List Digit4) : digits4 w.length (eval4 w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.length_cons,digits4,eval4]
    have h : (a.val+4*eval4 w)/4=eval4 w := by omega
    have h' : Fin.ofNat 4 (a.val+4*eval4 w)=a := by apply Fin.ext;change (_+4*_)%4=_; omega
    rw [h,h',ih]
theorem eval_bound (w : List Digit4) : eval4 w < 4^w.length := by
  induction w with
  | nil => decide
  | cons a w ih => simp only [List.length_cons,eval4,pow_succ]; omega
theorem eval_append (v w : List Digit4) : eval4 (v++w) = eval4 v + 4^v.length * eval4 w := by
  induction v with
  | nil => simp [eval4]
  | cons a v ih => simp only [List.cons_append, eval4,List.length_cons,ih,pow_succ];ring
end A303762Cert
