import Bridge236
namespace A303762Cert
set_option maxRecDepth 16000
abbrev PairM (σ : Type) := Machine (Fin 16) σ
def Rel {σ : Type} [Zero σ] (M : PairM σ) (x y : Nat) : Prop := ∃ n, x<4^n ∧ y<4^n ∧ M.accept (M.run 0 (pw n x y)) = true
abbrev Before := Rel L
abbrev Step := Rel S
private theorem padding {σ} (M : PairM σ) (h : ∀ i, M.accept (M.step i 0) = M.accept i) (q) (n : Nat) : M.accept (M.run q (List.replicate n 0)) = M.accept q := by
 induction n generalizing q with
 | zero => rfl
 | succ n ih => rw [List.replicate_succ,Machine.run,ih,h]
theorem at_large {σ} [Zero σ] (M : PairM σ) (h : ∀ i, M.accept (M.step i 0) = M.accept i) {n x y} (hx : x<4^n) (hy : y<4^n) : Rel M x y ↔ M.accept (M.run 0 (pw n x y)) = true := by
 refine ⟨?_,fun e => ⟨n,hx,hy,e⟩⟩; rintro ⟨k,hk,hy',ha⟩
 rcases le_total k n with hn|hn
 · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
   simpa only [pad_words _ _ _ _ hk hy',run_append,padding _ h] using ha
 · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
   simpa only [pad_words _ _ _ _ hx hy,run_append,padding _ h] using ha
theorem lpad : ∀ i, L.accept (L.step i 0) = L.accept i := by decide +kernel
theorem spad : ∀ i, S.accept (S.step i 0) = S.accept i := by decide +kernel
theorem big3 (x y z : Nat) : ∃ n, x<4^n ∧ y<4^n ∧ z<4^n := by
 let n := x+y+z+1
 have h := (show n < 4^n from Nat.lt_pow_self (by decide))
 exact ⟨n,by dsimp [n] at *;omega,by dsimp [n] at *;omega,by dsimp [n] at *;omega⟩
private theorem exz_tw (n x y z) : ((tw n x y z).all exz = true) ↔ digits4 n x = digits4 n z := by
 have hh : ∀ a b c, exz (trpack a b c) = (a==c) := by decide
 induction n generalizing x y z with
 | zero => simp [tw,digits4]
 | succ n ih => simp [tw,digits4,hh,ih]
theorem before_step {x y} (hs : Step x y) (z : Nat) : Before z y ↔ Before z x ∨ z=x := by
 obtain ⟨n,hx,hy,hz⟩ := big3 x y z
 have h := wordHistory (tw n x y z) (by simpa using (at_large S spad hx hy).mp hs)
 rw [tw_zy,tw_zx] at h
 unfold Before; rw [at_large L lpad hz hy,at_large L lpad hz hx,h,Bool.or_eq_true,exz_tw]
 have : digits4 n x = digits4 n z ↔ z=x := ⟨fun e => by simpa only [eval_digs hx,eval_digs hz] using congrArg eval4 e.symm,by rintro rfl;rfl⟩
 rw [this]
theorem nextRel {u x} (hs : Step u x) : ∃ y, Step x y := by
 obtain ⟨n,hu,hx,h⟩ := hs
 obtain ⟨v,hv,ha⟩ := nextWord _ h
 have he : valueAt bx v = x := by rw [valueAt,hv,pwy,eval_append,eval_digs hx];simp [eval4]
 refine ⟨valueAt byD v,v.length,?_,?_,?_⟩
 · rw [← he]; simpa only [valueAt,List.length_map] using eval_bound (v.map bx)
 · simpa only [valueAt,List.length_map] using eval_bound (v.map byD)
 · rwa [← he,pw_decode]
theorem startRel : Step 0 1 := ⟨1,by decide,by decide,by decide⟩
private def diagSet : Finset (Fin 48) := {0,1,6,11,16,19,40,46}
private theorem diagAux (n x : Nat) (q : Fin 48) (hq : q ∈ diagSet) : L.accept (L.run q (pw n x x)) = false := by
 have hf : ∀ i ∈ diagSet, L.accept i = false := by decide +kernel
 have hc : ∀ i ∈ diagSet, ∀ a : D, L.step i (pack a a) ∈ diagSet := by decide +kernel
 induction n generalizing x q with
 | zero => exact hf q hq
 | succ n ih => exact ih _ _ (hc _ hq _)
theorem diagNo (x : Nat) : ¬ Before x x := by rintro ⟨n,_,_,h⟩; rw [diagAux n x 0 (by decide)] at h; contradiction
private def atZeroSet : Finset (Fin 48) := {0,1,2,3,4,17,23,46}
private theorem atZeroAux (n x : Nat) (q : Fin 48) (hq : q ∈ atZeroSet) : L.accept (L.run q (pw n x 0)) = false := by
 have hf : ∀ i ∈ atZeroSet, L.accept i = false := by decide +kernel
 have hc : ∀ i ∈ atZeroSet, ∀ a : D, L.step i (pack a 0) ∈ atZeroSet := by decide +kernel
 induction n generalizing x q with
 | zero => exact hf q hq
 | succ n ih => exact ih _ _ (hc _ hq _)
theorem atZeroNo (x : Nat) : ¬ Before x 0 := by rintro ⟨n,_,_,h⟩; rw [atZeroAux n x 0 (by decide)] at h; contradiction
end A303762Cert
