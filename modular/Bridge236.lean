import Core303762
import NumPop
import Digits
namespace A303762Cert
def rawNat (x y z : ℕ) : Raw :=
 ⟨x&&&y == x,x&&&y == y,z&&&x == z,z&&&x == x,decide ((x^^^z)<(x^^^y)),decide (z<y),z == x,min 2 (pop4 (x^^^z))⟩
def dx (a : GK) : Digit4 := Fin.ofNat 4 a.val
def dy (a : GK) : Digit4 := Fin.ofNat 4 (a.val/4)
def dz (a : GK) : Digit4 := ⟨a.val/16, by omega⟩
private theorem cat_beq {m a c : Nat} (ha : a<2^m) (hc : c<2^m) (b d : Nat) :
 (cat4 m a b == cat4 m c d) = ((a==c) && (b==d)) := by simp [beq_eq_decide,cat_eq ha hc]
private theorem cat_dlt {m a c : Nat} (ha : a<2^m) (hc : c<2^m) (b d : Nat) :
 decide (cat4 m a b < cat4 m c d) = (if b == d then decide (a<c) else decide (b<d)) := by
   by_cases h : b=d <;> simp [cat_lt ha hc,h]
private theorem dxor (a : GK) : (dx a).val ^^^ (dz a).val = (dx a).val ^^^ (dy a).val ↔ (dy a).val=(dz a).val := by revert a;decide
private theorem dpop (a : GK) : pop4 ((dx a).val^^^(dz a).val) = (if ((dx a).val^^^(dz a).val)%2 == 0 then 0 else 1) + ((dx a).val^^^(dz a).val)/2 := by revert a;decide
theorem raw_cat {x y z m : ℕ} (hx : x<2^m) (hy : y<2^m) (hz : z<2^m) (a : GK) :
 rawStep (rawNat x y z) a = rawNat (cat4 m x (dx a).val) (cat4 m y (dy a).val) (cat4 m z (dz a).val) := by
  have hxy := Nat.xor_lt_two_pow hx hy
  have hxz := Nat.xor_lt_two_pow hx hz
  have ha : x&&&y < 2^m := lt_of_le_of_lt Nat.and_le_left hx
  have hb : z&&&x < 2^m := lt_of_le_of_lt Nat.and_le_left hz
  unfold rawNat rawStep
  simp only [cat_xor hx hz,cat_xor hx hy,cat_and hx hy,cat_and hz hx,
    cat_beq ha hx,cat_beq ha hy,cat_beq hb hz,cat_beq hb hx,cat_beq hz hx,
    cat_dlt hxz hxy,cat_dlt hz hy,cat_pop hxz,dpop]
  have hcomp : (((dx a).val^^^(dz a).val) == ((dx a).val^^^(dy a).val)) = ((dy a).val == (dz a).val) := by simp only [beq_eq_decide,dxor]
  rw [hcomp]; simp only [dx,dy,dz,Fin.val_ofNat]; congr 1
  · simp only [beq_iff_eq]; by_cases h : a.val / 4 % 4 = a.val / 16 <;> simp_all [eq_comm] <;> rfl
  · have clamp (p q : ℕ) : min 2 (min 2 p + q) = min 2 (p+q) := by omega
    exact clamp _ _
theorem run_append {α σ : Type} (M : Machine α σ) (q : σ) (v w : List α) : M.run q (v++w) = M.run (M.run q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih => exact ih _
def valueAt {α : Type} (f : α → Digit4) (w : List α) := eval4 (w.map f)
theorem radix (n : ℕ) : 4^n = 2^(2*n) := by rw [pow_mul]; norm_num
private theorem valSnoc {α : Type} (f : α → Digit4) (v : List α) (a : α) :
 valueAt f (v++[a]) = cat4 (2*v.length) (valueAt f v) (f a).val := by
 simp [valueAt,eval_append,eval4,cat4,radix,Nat.add_comm]
theorem valBound {α : Type} (f : α → Digit4) (v : List α) : valueAt f v < 2^(2*v.length) := by
 simpa [valueAt,radix] using eval_bound (v.map f)
theorem rawEval (w : List GK) : rawM.run (rawNat 0 0 0) w = rawNat (valueAt dx w) (valueAt dy w) (valueAt dz w) := by
 induction w using List.reverseRecOn with
 | nil => rfl
 | append_singleton v a ih => rw [run_append,ih]; simp only [Machine.run,valSnoc]; apply raw_cat <;> apply valBound
def pw : Nat → Nat → Nat → List (Fin 16)
 | 0,_,_ => []
 | n+1,x,y => pack (Fin.ofNat 4 x) (Fin.ofNat 4 y) :: pw n (x/4) (y/4)
def trpack (x y z : D) : Fin 64 := Fin.ofNat _ (x.val+4*y.val+16*z.val)
def tw : Nat → Nat → Nat → Nat → List (Fin 64)
 | 0,_,_,_ => []
 | n+1,x,y,z => trpack (Fin.ofNat 4 x) (Fin.ofNat 4 y) (Fin.ofNat 4 z) :: tw n (x/4) (y/4) (z/4)
@[simp] theorem bx_pack (x y : D) : bx (pack x y) = x := by revert x y; decide
@[simp] theorem by_pack (x y : D) : byD (pack x y) = y := by revert x y; decide
@[simp] theorem pack_proj (a : Fin 16) : pack (bx a) (byD a) = a := by revert a; decide
@[simp] theorem pwx (n x y) : (pw n x y).map bx = digits4 n x := by induction n generalizing x y <;> simp [pw,digits4, *]
@[simp] theorem pwy (n x y) : (pw n x y).map byD = digits4 n y := by induction n generalizing x y <;> simp [pw,digits4, *]
theorem pw_decode (v : List (Fin 16)) : pw v.length (valueAt bx v) (valueAt byD v) = v := by
 induction v with
 | nil => rfl
 | cons a v ih =>
   have hj (f : Fin 16 → D) : valueAt f (a::v) / 4 = valueAt f v := by
     change ((f a).val + 4*valueAt f v) / 4 = valueAt f v; omega
   have hk (f : Fin 16 → D) : Fin.ofNat 4 (valueAt f (a::v)) = f a := by
     apply Fin.ext; change ((f a).val+4*_)%4 = _; omega
   simp only [List.length_cons,pw,hj,hk,ih,pack_proj]
@[simp] theorem xy_pack (x y z : D) : xy (trpack x y z) = pack x y := by revert x y z;decide
@[simp] theorem zy_pack (x y z : D) : zy (trpack x y z) = pack z y := by revert x y z;decide
@[simp] theorem zx_pack (x y z : D) : zx (trpack x y z) = pack z x := by revert x y z;decide
@[simp] theorem dx_pack (x y z : D) : dx (trpack x y z) = x := by revert x y z;decide
@[simp] theorem dy_pack (x y z : D) : dy (trpack x y z) = y := by revert x y z;decide
@[simp] theorem dz_pack (x y z : D) : dz (trpack x y z) = z := by revert x y z;decide
@[simp] theorem tw_xy (n x y z) : (tw n x y z).map xy = pw n x y := by induction n generalizing x y z <;> simp [tw,pw, *]
@[simp] theorem tw_zy (n x y z) : (tw n x y z).map zy = pw n z y := by induction n generalizing x y z <;> simp [tw,pw, *]
@[simp] theorem tw_zx (n x y z) : (tw n x y z).map zx = pw n z x := by induction n generalizing x y z <;> simp [tw,pw, *]
@[simp] theorem tw_dx (n x y z) : (tw n x y z).map dx = digits4 n x := by induction n generalizing x y z <;> simp [tw,digits4, *]
@[simp] theorem tw_dy (n x y z) : (tw n x y z).map dy = digits4 n y := by induction n generalizing x y z <;> simp [tw,digits4, *]
@[simp] theorem tw_dz (n x y z) : (tw n x y z).map dz = digits4 n z := by induction n generalizing x y z <;> simp [tw,digits4, *]
theorem pad_words (n x y k : Nat) (hx : x<4^n) (hy : y<4^n) :
 pw (n+k) x y = pw n x y ++ List.replicate k 0 := by
 induction n generalizing x y with
 | zero =>
   have ex : x=0 := by simpa using hx
   have ey : y=0 := by simpa using hy
   subst x; subst y; simp only [Nat.zero_add,pw,List.nil_append]; induction k with
   | zero => rfl
   | succ k ih => simp [pw,ih,List.replicate_succ]; rfl
 | succ n ih =>
   have h (t : Nat) (ht : t<4^(n+1)) : t/4<4^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using ht)
   rw [Nat.succ_add]; simp [pw,ih _ _ (h _ hx) (h _ hy)]
end A303762Cert
