import Relations236
namespace A303762Cert
set_option maxRecDepth 16000
theorem earlier_of_bad {x y : Nat} (s : Step x y) (z) (bad : rawAccept (rawNat x y z) = true) : Before z x := by
 obtain ⟨n,hx,hy,hz⟩ := big3 x y z
 let w := tw n x y z
 have hxy : w.map gxy = pw n x y := tw_xy ..
 have hzx : w.map gzx = pw n z x := tw_zx ..
 have hv : rawAccept (rawM.run (rawNat 0 0 0) w) = true := by
   rw [rawEval]; simpa only [w,valueAt,tw_dx,tw_dy,tw_dz,eval_digs hx,eval_digs hy,eval_digs hz] using bad
 have hp := (rawCorrect w).symm.trans hv
 have h := wordGreedy w (by rw [hxy];exact (at_large S spad hx hy).mp s) hp
 exact (at_large L lpad hz hx).mpr (hzx ▸ h)
private theorem hstepcnt : ∀ (q : Fin 3) a, (H.step q a).val = min 2 (q.val + pop4 ((bx a).val^^^(byD a).val)) := by decide
private theorem hsum (w : List (Fin 16)) : (H.run 0 w).val = min 2 (pop4 (valueAt bx w ^^^ valueAt byD w)) := by
 induction w using List.reverseRecOn with
 | nil => rfl
 | append_singleton v a ih =>
   have e (f : Fin 16 → D) : valueAt f (v++[a]) = cat4 (2*v.length) (valueAt f v) (f a).val := by simp [valueAt,eval_append,eval4,cat4,radix,Nat.add_comm]
   have hc := Nat.xor_lt_two_pow (valBound bx v) (valBound byD v)
   rw [run_append,Machine.run,Machine.run,hstepcnt,ih,e,e,cat_xor (valBound bx v) (valBound byD v),cat_pop hc]
   have clamp (p q : ℕ) : min 2 (min 2 p + q) = min 2 (p+q) := by omega
   exact clamp _ _
theorem step_one {x y} (s : Step x y) : ∃ i, x^^^y = 2^i := by
 obtain ⟨n,hx,hy,h⟩ := s
 have ha := wordToggle _ h
 have hh : ∀ q, H.accept q = true → q.val = 1 := by decide
 have hp := hh _ ha
 rw [hsum] at hp; simp only [valueAt,pwx,pwy,eval_digs hx,eval_digs hy] at hp
 have hn : (x^^^y).bitIndices.length = 1 := by unfold pop4 at hp;omega
 obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hn
 refine ⟨i,?_⟩; have := Nat.sum_map_two_pow_bitIndices (x^^^y); simpa [hi] using this.symm
end A303762Cert
