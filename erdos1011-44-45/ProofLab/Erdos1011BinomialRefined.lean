import ProofLab.Erdos1011Universe
import BinomialPacking

/- Erdős #1011, 이항 가격 refined (coverage+slack) bound.
행별 최적 가격표로 cap별 surplus bound를 1씩 내린다:
s=9 cap4/5/6 → 42/46/50, s=10 cap4/5/7 → 54/58/65.
가격표는 scripts/erdos1011/gen_universe.py와 같은 방식으로
파이썬에서 계산해 packed한 것이다. -/

open SimpleGraph

/-- cap + coverage에서 surplus bound (일반형). -/
theorem erdos1011_surplus_le_of_cap_coverage {s α q : Nat}
    (price : Nat → Nat → Nat × Nat)
    (hrows : ∀ r j : Fin (s + 1), 1 ≤ j.val → j.val ≤ r.val →
      j.val ≤ α →
      Erdos1011.Packing.Uniform.binomialRow s α r.val j.val
        (price r.val j.val).1 (price r.val j.val).2 ≤
        if r.val = s then 2 * q + 1 else 2 * q + 3)
    {A B : Finset (Finset (Fin s))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hne : ∀ I : Finset (Fin s), I ∈ A ∨ I ∈ B → I.Nonempty)
    (cap : ∀ I : Finset (Fin s), I ∈ A ∨ I ∈ B → I.card ≤ α) :
    Erdos1011.supportSurplus A B ≤ q := by
  have size : ∀ I ∈ A ∪ B, I.card ≤ α :=
    fun I hI => cap I (Finset.mem_union.mp hI)
  apply erdos1011_supportSurplus_le_of_values_coverage (U := A ∪ B)
    Finset.subset_union_left Finset.subset_union_right hcompat hcov
  intro R J hJ hJR
  refine ⟨(price R.card J.card).1, (price R.card J.card).2, ?_⟩
  have hval := Erdos1011.Packing.Uniform.value_le_binomialRow (A ∪ B)
    R J hJR (price R.card J.card).1 (price R.card J.card).2 size
  have hR : R.card ≤ s := by
    have := Finset.card_le_univ R
    simpa using this
  have hJc : J.card ≤ s := by
    have := Finset.card_le_univ J
    simpa using this
  have hJpos : 1 ≤ J.card :=
    Finset.Nonempty.card_pos (hne J (Finset.mem_union.mp hJ))
  have hrow : Erdos1011.Packing.Uniform.binomialRow s α R.card
        J.card (price R.card J.card).1 (price R.card J.card).2 ≤
        if R.card = s then 2 * q + 1 else 2 * q + 3 :=
    hrows ⟨R.card, by omega⟩ ⟨J.card, by omega⟩ hJpos
      (Finset.card_le_card hJR) (size J hJ)
  by_cases hfull : R = Finset.univ
  · have hcard : R.card = s := by rw [hfull]; simp
    rw [ite_eq_left hfull]
    have hif : (if R.card = s then 2 * q + 1 else 2 * q + 3) =
        2 * q + 1 := if_pos hcard
    omega
  · have hcard : R.card ≠ s := by
      intro h
      exact hfull (Finset.eq_univ_of_card R (by simp [h]))
    rw [ite_eq_right hfull]
    simp only [hcard, ite_false] at hrow
    omega


/-- s=9, cap=4 행별 최적 가격표 (10비트 packed,
인덱스 |R|*8+|J|, 항목 a+32b). -/
def erdos1011BinomTable9_4 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 264, 256, 0, 0, 0, 0, 0, 0, 264, 264, 256, 0, 0, 0, 0, 0, 264, 264, 264, 256, 0, 0, 0, 0, 264, 264, 264, 262, 0, 0, 0, 0, 198, 262, 262, 260, 0, 0, 0, 0, 132, 196, 260, 260, 0, 0, 0, 0, 99, 163, 195, 259, 0, 0, 0, 0, 66, 130, 194, 194, 0, 0, 0]

def erdos1011BinomPrice9_4 (r j : Nat) : Nat × Nat :=
  let e := erdos1011BinomTable9_4[r * 8 + j]?.getD 0
  (e % 32, e / 32)

set_option maxRecDepth 65536 in
theorem erdos1011_binom_rows9_4 :
    ∀ r j : Fin 10, 1 ≤ j.val → j.val ≤ r.val → j.val ≤ 4 →
      Erdos1011.Packing.Uniform.binomialRow 9 4 r.val j.val
        (erdos1011BinomPrice9_4 r.val j.val).1
        (erdos1011BinomPrice9_4 r.val j.val).2 ≤
        if r.val = 9 then 2 * 42 + 1 else 2 * 42 + 3 := by
  intro r j h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases r <;> fin_cases j <;> revert h1 h2 h3 <;> decide +kernel

/-- s=9, cap≤4, coverage이면 surplus≤42. -/
theorem erdos1011_surplus_le_42_of_cap4_9
    {A B : Finset (Finset (Fin 9))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    (hne : ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B → I.Nonempty)
    (cap : ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B → I.card ≤ 4) :
    Erdos1011.supportSurplus A B ≤ 42 :=
  erdos1011_surplus_le_of_cap_coverage
    erdos1011BinomPrice9_4 erdos1011_binom_rows9_4
    hcompat hcov hne cap


/-- s=9, cap=5 행별 최적 가격표 (10비트 packed,
인덱스 |R|*8+|J|, 항목 a+32b). -/
def erdos1011BinomTable9_5 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 320, 0, 0, 0, 0, 0, 0, 0, 330, 320, 0, 0, 0, 0, 0, 0, 330, 330, 320, 0, 0, 0, 0, 0, 330, 330, 330, 320, 0, 0, 0, 0, 264, 328, 328, 328, 320, 0, 0, 0, 198, 262, 326, 325, 324, 0, 0, 0, 132, 196, 260, 324, 323, 0, 0, 0, 99, 163, 227, 259, 322, 0, 0, 0, 66, 130, 194, 258, 258, 0, 0]

def erdos1011BinomPrice9_5 (r j : Nat) : Nat × Nat :=
  let e := erdos1011BinomTable9_5[r * 8 + j]?.getD 0
  (e % 32, e / 32)

set_option maxRecDepth 65536 in
theorem erdos1011_binom_rows9_5 :
    ∀ r j : Fin 10, 1 ≤ j.val → j.val ≤ r.val → j.val ≤ 5 →
      Erdos1011.Packing.Uniform.binomialRow 9 5 r.val j.val
        (erdos1011BinomPrice9_5 r.val j.val).1
        (erdos1011BinomPrice9_5 r.val j.val).2 ≤
        if r.val = 9 then 2 * 46 + 1 else 2 * 46 + 3 := by
  intro r j h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases r <;> fin_cases j <;> revert h1 h2 h3 <;> decide +kernel

/-- s=9, cap≤5, coverage이면 surplus≤46. -/
theorem erdos1011_surplus_le_46_of_cap5_9
    {A B : Finset (Finset (Fin 9))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    (hne : ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B → I.Nonempty)
    (cap : ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B → I.card ≤ 5) :
    Erdos1011.supportSurplus A B ≤ 46 :=
  erdos1011_surplus_le_of_cap_coverage
    erdos1011BinomPrice9_5 erdos1011_binom_rows9_5
    hcompat hcov hne cap


/-- s=9, cap=6 행별 최적 가격표 (10비트 packed,
인덱스 |R|*8+|J|, 항목 a+32b). -/
def erdos1011BinomTable9_6 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 0, 0, 0, 0, 0, 0, 0, 396, 384, 0, 0, 0, 0, 0, 0, 396, 396, 384, 0, 0, 0, 0, 0, 330, 394, 394, 384, 0, 0, 0, 0, 264, 328, 392, 392, 384, 0, 0, 0, 198, 262, 326, 389, 388, 384, 0, 0, 132, 196, 260, 324, 387, 384, 0, 0, 99, 163, 227, 291, 322, 384, 0, 0, 66, 130, 194, 258, 258, 384, 0]

def erdos1011BinomPrice9_6 (r j : Nat) : Nat × Nat :=
  let e := erdos1011BinomTable9_6[r * 8 + j]?.getD 0
  (e % 32, e / 32)

set_option maxRecDepth 65536 in
theorem erdos1011_binom_rows9_6 :
    ∀ r j : Fin 10, 1 ≤ j.val → j.val ≤ r.val → j.val ≤ 6 →
      Erdos1011.Packing.Uniform.binomialRow 9 6 r.val j.val
        (erdos1011BinomPrice9_6 r.val j.val).1
        (erdos1011BinomPrice9_6 r.val j.val).2 ≤
        if r.val = 9 then 2 * 50 + 1 else 2 * 50 + 3 := by
  intro r j h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases r <;> fin_cases j <;> revert h1 h2 h3 <;> decide +kernel

/-- s=9, cap≤6, coverage이면 surplus≤50. -/
theorem erdos1011_surplus_le_50_of_cap6_9
    {A B : Finset (Finset (Fin 9))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    (hne : ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B → I.Nonempty)
    (cap : ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B → I.card ≤ 6) :
    Erdos1011.supportSurplus A B ≤ 50 :=
  erdos1011_surplus_le_of_cap_coverage
    erdos1011BinomPrice9_6 erdos1011_binom_rows9_6
    hcompat hcov hne cap


/-- s=10, cap=4 행별 최적 가격표 (10비트 packed,
인덱스 |R|*8+|J|, 항목 a+32b). -/
def erdos1011BinomTable10_4 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 264, 256, 0, 0, 0, 0, 0, 0, 264, 264, 256, 0, 0, 0, 0, 0, 264, 264, 264, 256, 0, 0, 0, 0, 264, 264, 264, 264, 0, 0, 0, 0, 264, 264, 264, 262, 0, 0, 0, 0, 198, 262, 262, 260, 0, 0, 0, 0, 132, 196, 260, 260, 0, 0, 0, 0, 99, 163, 195, 259, 0, 0, 0, 0, 66, 130, 194, 194, 0, 0, 0]

def erdos1011BinomPrice10_4 (r j : Nat) : Nat × Nat :=
  let e := erdos1011BinomTable10_4[r * 8 + j]?.getD 0
  (e % 32, e / 32)

set_option maxRecDepth 65536 in
theorem erdos1011_binom_rows10_4 :
    ∀ r j : Fin 11, 1 ≤ j.val → j.val ≤ r.val → j.val ≤ 4 →
      Erdos1011.Packing.Uniform.binomialRow 10 4 r.val j.val
        (erdos1011BinomPrice10_4 r.val j.val).1
        (erdos1011BinomPrice10_4 r.val j.val).2 ≤
        if r.val = 10 then 2 * 54 + 1 else 2 * 54 + 3 := by
  intro r j h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases r <;> fin_cases j <;> revert h1 h2 h3 <;> decide +kernel

/-- s=10, cap≤4, coverage이면 surplus≤54. -/
theorem erdos1011_surplus_le_54_of_cap4_10
    {A B : Finset (Finset (Fin 10))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    (hne : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.Nonempty)
    (cap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 4) :
    Erdos1011.supportSurplus A B ≤ 54 :=
  erdos1011_surplus_le_of_cap_coverage
    erdos1011BinomPrice10_4 erdos1011_binom_rows10_4
    hcompat hcov hne cap


/-- s=10, cap=5 행별 최적 가격표 (10비트 packed,
인덱스 |R|*8+|J|, 항목 a+32b). -/
def erdos1011BinomTable10_5 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 320, 0, 0, 0, 0, 0, 0, 0, 330, 320, 0, 0, 0, 0, 0, 0, 330, 330, 320, 0, 0, 0, 0, 0, 330, 330, 330, 320, 0, 0, 0, 0, 330, 330, 330, 330, 320, 0, 0, 0, 264, 328, 328, 328, 326, 0, 0, 0, 198, 262, 326, 325, 324, 0, 0, 0, 132, 196, 260, 324, 324, 0, 0, 0, 99, 163, 227, 259, 323, 0, 0, 0, 66, 130, 194, 258, 258, 0, 0]

def erdos1011BinomPrice10_5 (r j : Nat) : Nat × Nat :=
  let e := erdos1011BinomTable10_5[r * 8 + j]?.getD 0
  (e % 32, e / 32)

set_option maxRecDepth 65536 in
theorem erdos1011_binom_rows10_5 :
    ∀ r j : Fin 11, 1 ≤ j.val → j.val ≤ r.val → j.val ≤ 5 →
      Erdos1011.Packing.Uniform.binomialRow 10 5 r.val j.val
        (erdos1011BinomPrice10_5 r.val j.val).1
        (erdos1011BinomPrice10_5 r.val j.val).2 ≤
        if r.val = 10 then 2 * 58 + 1 else 2 * 58 + 3 := by
  intro r j h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases r <;> fin_cases j <;> revert h1 h2 h3 <;> decide +kernel

/-- s=10, cap≤5, coverage이면 surplus≤58. -/
theorem erdos1011_surplus_le_58_of_cap5_10
    {A B : Finset (Finset (Fin 10))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    (hne : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.Nonempty)
    (cap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 5) :
    Erdos1011.supportSurplus A B ≤ 58 :=
  erdos1011_surplus_le_of_cap_coverage
    erdos1011BinomPrice10_5 erdos1011_binom_rows10_5
    hcompat hcov hne cap


/-- s=10, cap=7 행별 최적 가격표 (10비트 packed,
인덱스 |R|*8+|J|, 항목 a+32b). -/
def erdos1011BinomTable10_7 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 0, 0, 0, 0, 0, 0, 460, 448, 0, 0, 0, 0, 0, 0, 460, 460, 448, 0, 0, 0, 0, 0, 396, 460, 460, 448, 0, 0, 0, 0, 330, 394, 458, 458, 448, 0, 0, 0, 264, 328, 392, 456, 454, 448, 0, 0, 198, 262, 326, 389, 452, 452, 448, 0, 132, 196, 260, 324, 388, 450, 448, 0, 99, 163, 227, 291, 323, 386, 448, 0, 66, 130, 194, 258, 322, 322, 448]

def erdos1011BinomPrice10_7 (r j : Nat) : Nat × Nat :=
  let e := erdos1011BinomTable10_7[r * 8 + j]?.getD 0
  (e % 32, e / 32)

set_option maxRecDepth 65536 in
theorem erdos1011_binom_rows10_7 :
    ∀ r j : Fin 11, 1 ≤ j.val → j.val ≤ r.val → j.val ≤ 7 →
      Erdos1011.Packing.Uniform.binomialRow 10 7 r.val j.val
        (erdos1011BinomPrice10_7 r.val j.val).1
        (erdos1011BinomPrice10_7 r.val j.val).2 ≤
        if r.val = 10 then 2 * 65 + 1 else 2 * 65 + 3 := by
  intro r j h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases r <;> fin_cases j <;> revert h1 h2 h3 <;> decide +kernel

/-- s=10, cap≤7, coverage이면 surplus≤65. -/
theorem erdos1011_surplus_le_65_of_cap7_10
    {A B : Finset (Finset (Fin 10))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    (hne : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.Nonempty)
    (cap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 7) :
    Erdos1011.supportSurplus A B ≤ 65 :=
  erdos1011_surplus_le_of_cap_coverage
    erdos1011BinomPrice10_7 erdos1011_binom_rows10_7
    hcompat hcov hne cap


#print axioms erdos1011_surplus_le_of_cap_coverage
